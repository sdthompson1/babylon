-- Functions to read and work with Babylon package files (package.toml).

module Babv.Package
  ( Package(..)
  , loadRootPackageAndDependencies
  , addTrailingSlash
  ) where

import Babv.Base
import Babv.Toml
import Control.Monad (forM, unless, when)
import Data.Char (isAscii, isAlphaNum)
import Data.IORef
import Data.List (find, intercalate, isSuffixOf, sort)
import System.Directory (doesDirectoryExist, listDirectory)

-- Data structure representing a package.
data Package = Package
  { pkgName :: String
  , pkgVersion :: String
  , pkgDeps :: [(String, String)]      -- dependencies (name and minimum version)
  , pkgPrefix :: FilePath              -- the package's directory: ends in a slash, or is ""
  , pkgExportedModules :: [String]
  , pkgMainModule :: Maybe String
  , pkgMainFunction :: Maybe String
  , pkgModules :: [(String, FilePath)] -- every module under src (module name and filename)
  }

packageTomlName :: String
packageTomlName = "package.toml"

-- Add a trailing slash to a path if needed ("" stays; anything else must end in a slash)
addTrailingSlash :: FilePath -> FilePath
addTrailingSlash path
  | null path || last path == '/' = path
  | otherwise = path ++ "/"

-- Compare two version strings. Versions are compared component-wise, where components
-- are separated by dots.
versionCompare :: String -> String -> Ordering
versionCompare [] [] = EQ
versionCompare [] _ = LT
versionCompare _ [] = GT
versionCompare a b =
  let (compA, restA) = break (== '.') a
      (compB, restB) = break (== '.') b
  in case componentCompare compA compB of
       EQ -> case (restA, restB) of
               (_ : restA', _ : restB') -> versionCompare restA' restB'
               (_ : _, []) -> GT    -- example: 1.2 and 1
               ([], _ : _) -> LT    -- example: 1 and 1.2
               ([], []) -> EQ
       r -> r

-- If both components are entirely numeric digits (0-9) then they are compared
-- as numbers, otherwise as strings.
componentCompare :: String -> String -> Ordering
componentCompare a b
  | all isDigit09 a && all isDigit09 b = compare (number a) (number b)
  | otherwise = compare a b
  where
    isDigit09 c = c >= '0' && c <= '9'
    number :: String -> Integer
    number ds = if null ds then 0 else read ds

-- Package names must be non-empty and made entirely from alphanumerics, underscores
-- and hyphens.
validPackageName :: String -> Bool
validPackageName name =
  not (null name) && all (\c -> isAscii c && (isAlphaNum c || c == '_' || c == '-')) name

-- Discover the modules of a package. Any file of the form src/A/B/C.b is considered
-- to represent the module A.B.C. Only valid Babylon module names (consisting of
-- ASCII alphanumeric characters and underscores) are included.
listModules :: FilePath -> IO [(String, FilePath)]
listModules prefix = do
  let src = prefix ++ "src"
  exists <- doesDirectoryExist src
  if exists then go src [] else return []
  where
    go dir comps = do
      entries <- sort <$> listDirectory dir
      found <- forM entries $ \entry -> do
        let path = dir ++ "/" ++ entry
        isDir <- doesDirectoryExist path
        if isDir
          then if validComponent entry then go path (comps ++ [entry]) else return []
          else if ".b" `isSuffixOf` entry && validComponent (dropEnd 2 entry)
                 then return [(intercalate "." (comps ++ [dropEnd 2 entry]), path)]
                 else return []
      return (concat found)
    validComponent comp =
      not (null comp) && all (\c -> isAscii c && (isAlphaNum c || c == '_')) comp
    dropEnd n xs = take (length xs - n) xs

-- Read the [dependencies] or [system-packages] table.
readDeps :: FilePath -> Table -> IO [(String, String)]
readDeps filename table = forM table $ \(name, v) ->
  case v of
    String version -> return (name, version)
    _ -> failWith (filename ++ ": invalid version string found for '" ++ name ++ "'")

-- Try to load a specific package (name and version) from a given path prefix.
-- Returns Nothing if there is no package.toml file there, or if it is not the
-- package that was asked for.
-- An unreadable or malformed package.toml file ends the run.
loadPackage :: FilePath -> Maybe (String, String) -> IO (Maybe Package)
loadPackage prefix requested = do
  let filename = prefix ++ packageTomlName
  mconf <- readTomlFile ("Failed to open: " ++) filename
  case mconf of
    Nothing -> return Nothing
    Just conf -> do
      packageTbl <- case lookupTable "package" conf of
        Just t -> return t
        Nothing -> failWith (filename ++ ": missing [package]")
      name <- lookupString filename packageTbl "name"
      unless (validPackageName name) $
        failWith (filename ++ ": invalid package name '" ++ name ++ "'")
      let version = lookupStringOr "" packageTbl "version"
      if maybe False (/= (name, version)) requested
        then return Nothing
        else do
          modulesTbl <- case lookupTable "modules" conf of
            Just t -> return t
            Nothing -> failWith (filename ++ ": missing [modules]")
          let nonEmpty s = if null s then Nothing else Just s
              mainModule = nonEmpty (lookupStringOr "" modulesTbl "main-module")
              mainFunction = nonEmpty (lookupStringOr "" modulesTbl "main-function")
          exported <- lookupStringArray filename modulesTbl "exported-modules"
          deps <- maybe (return []) (readDeps filename) (lookupTable "dependencies" conf)
          _ <- maybe (return []) (readDeps filename) (lookupTable "system-packages" conf)
          modules <- listModules prefix
          return (Just Package
            { pkgName = name
            , pkgVersion = version
            , pkgDeps = deps
            , pkgPrefix = prefix
            , pkgExportedModules = exported
            , pkgMainModule = mainModule
            , pkgMainFunction = mainFunction
            , pkgModules = modules
            })

-- A newly loaded package must have an exported module or a main module (or both),
-- and any mentioned modules must actually exist.
checkExportedAndMainModules :: Package -> IO ()
checkExportedAndMainModules package = do
  let filename = pkgPrefix package ++ packageTomlName
      roots = pkgExportedModules package ++ maybe [] (: []) (pkgMainModule package)
  when (null roots) $
    failWith (filename ++ ": Package has no exported-modules or main-module")
  case find (\m -> m `notElem` map fst (pkgModules package)) roots of
    Just m -> failWith (filename ++ ": Module '" ++ m ++ "' not found in this package")
    Nothing -> return ()

-- The packages loaded so far, in the order in which they were first loaded.
type Loader = IORef [Package]

-- Look up a package by name. Returns Nothing if no package by that name has
-- been loaded yet.
lookupPackage :: Loader -> String -> IO (Maybe Package)
lookupPackage loader name = find ((== name) . pkgName) <$> readIORef loader

-- Load a package of a given name and minimum version, along with its dependencies.
--  - If a package of that name is already loaded, at the same or higher version,
--    it is returned immediately.
--  - Otherwise, the search path is checked for <name>/package.toml or
--    <name>-<version>/package.toml. If any of these exist, and contain a package of
--    exactly the requested name and version, then that is used (replacing the
--    previously loaded, lower-versioned, copy of the package, if there was one).
-- The intention is that if a package imports some-lib v0.2, then the user should
-- arrange for some-lib v0.2 to exist on disk. If both some-lib v0.2 and some-lib v0.4
-- are imported (by different packages), then both should exist on disk, but the higher
-- version is the one that gets used.
findPackage :: Loader -> [FilePath] -> String -> String -> IO ()
findPackage loader searchPath name version = do
  existing <- lookupPackage loader name
  case existing of
    Just e | versionCompare (pkgVersion e) version /= LT ->
      -- Its dependencies were loaded when it was (or are being loaded now,
      -- if the dependencies are circular).
      return ()
    _ -> do
      modifyIORef loader (filter ((/= name) . pkgName))
      found <- search searchPath
      case found of
        Nothing ->
          failWith ("Package '" ++ name ++ "' (version '" ++ version ++ "') not found on search path")
        Just package -> do
          modifyIORef loader (++ [package])
          checkExportedAndMainModules package
          loadDependencies loader searchPath package
  where
    search [] = return Nothing
    search (dir : dirs) = do
      first <- loadPackage (dir ++ name ++ "/") (Just (name, version))
      case first of
        Just package -> return (Just package)
        Nothing -> do
          second <- loadPackage (dir ++ name ++ "-" ++ version ++ "/") (Just (name, version))
          case second of
            Just package -> return (Just package)
            Nothing -> search dirs

-- Load the dependencies of a package, one after the other. If one of them
-- (through its own dependencies) replaces the package itself by a newer
-- version, the rest are skipped (because the newer version has already
-- loaded its own dependencies).
loadDependencies :: Loader -> [FilePath] -> Package -> IO ()
loadDependencies loader searchPath package = go (pkgDeps package)
  where
    go [] = return ()
    go ((name, version) : deps) = do
      findPackage loader searchPath name version
      current <- lookupPackage loader (pkgName package)
      case current of
        Just p | pkgVersion p == pkgVersion package -> go deps
        _ -> return ()

-- Load the root package (directly from rootPrefix/package.toml), along with everything
-- it depends on.
-- Returns the root package, and a list of all the packages (including the root).
loadRootPackageAndDependencies :: FilePath -> [FilePath] -> IO (Package, [Package])
loadRootPackageAndDependencies rootPrefix searchPath = do
  let filename = rootPrefix ++ packageTomlName
  mroot <- loadPackage rootPrefix Nothing
  root <- case mroot of
    Just package -> return package
    Nothing -> failWith ("File not found: " ++ filename)
  loader <- newIORef [root]
  checkExportedAndMainModules root
  loadDependencies loader searchPath root
  packages <- readIORef loader
  case find ((== pkgName root) . pkgName) packages of
    Just p | pkgVersion p == pkgVersion root -> return (root, packages)
    Just p ->
      failWith ("Root package (version '" ++ pkgVersion root
                ++ "') was replaced with newer version ('" ++ pkgVersion p ++ "') by a dependency!")
    Nothing -> failWith "Root package was removed by a dependency!"
