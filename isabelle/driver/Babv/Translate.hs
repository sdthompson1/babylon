-- babv translate: from a package on disk to one C file.
--
-- The root package (package.toml in the build root) and its dependencies
-- (found on the search path: the -p directories, then the paths of
-- babylon.toml) are read as the C compiler reads them. Every package
-- becomes one RawPackage of the generated code, with all the modules under
-- its src directory; the text of a module is only read if the compiler
-- looks at it. compile_packages (CodeExport.thy) then runs the whole
-- pipeline from the exported modules and the main module of the root
-- package: the front end, elaboration, link, normalisation, ghost erasure,
-- match compilation, the size check and the code generator. The generated
-- MiniC program is checked for extern C names that clash with mangled
-- names (extern_clashes) and printed as C to
-- <output-path>/c/<root package name>.c. See isabelle/minic/DESIGN.md,
-- section 11.

module Babv.Translate
  ( TranslateOptions(..)
  , translate
  ) where

import Babv.Base
import Babv.Config
import Babv.Package
import BabLoader (RawPackage_ext(..))
import CodeExport (compile_packages)
import CompileModules (CompileResult(..))
import MiniCPrint (print_program, default_print_opts, pO_Uninit_update, UninitPrint(..),
                   extern_clashes, extern_clash_message)
import qualified Str
import Control.Exception (IOException, try)
import Control.Monad (forM)
import System.Directory (createDirectoryIfMissing)
import System.Exit
import System.IO
import System.IO.Unsafe (unsafeInterleaveIO)

data TranslateOptions = TranslateOptions
  { optRoot :: Maybe FilePath        -- -r
  , optPackagePaths :: [FilePath]    -- -p, in the order given
  , optOutputPath :: Maybe FilePath  -- -o
  , optUninit :: UninitPrint         -- --uninit
  }

-- A text string (a name from package.toml, a file name) for the generated
-- code.
isabelle :: String -> IO [Str.Char]
isabelle text = toIsabelleString <$> textToBytes text

rawPackage :: Package -> IO (RawPackage_ext ())
rawPackage package = do
  name <- isabelle (pkgName package)
  deps <- mapM (isabelle . fst) (pkgDeps package)
  exported <- mapM isabelle (pkgExportedModules package)
  modules <- forM (pkgModules package) $ \(moduleName, file) -> do
    moduleName' <- isabelle moduleName
    file' <- isabelle file
    -- Only the modules that the loader reaches are read.
    text <- unsafeInterleaveIO (toIsabelleString <$> readBinaryFile file)
    return (moduleName', (file', text))
  return (RawPackage_ext name deps exported modules ())

-- Messages of the generated code (byte strings), one per line on stderr.
reportAndFail :: [[Str.Char]] -> IO a
reportAndFail messages = do
  mapM_ (\m -> bytesToText (fromIsabelleString m) >>= hPutStrLn stderr) messages
  exitWith (ExitFailure 1)

translate :: TranslateOptions -> IO ()
translate opts = do
  configPaths <- configPackagePaths
  let rootPrefix = maybe "" addTrailingSlash (optRoot opts)
      searchPath = map addTrailingSlash (optPackagePaths opts ++ configPaths)
      outputPrefix = maybe (rootPrefix ++ "buildv/") addTrailingSlash (optOutputPath opts)
  (root, packages) <- loadRootPackageAndDependencies rootPrefix searchPath
  (mainModule, mainFunction) <- case (pkgMainModule root, pkgMainFunction root) of
    (Just m, Just f) -> return (m, f)
    _ -> failWith (rootPrefix ++ "package.toml: the verified compiler needs a main function: "
                   ++ "'main-module' and 'main-function' must both be set in [modules]")
  rawPackages <- mapM rawPackage packages
  rootName <- isabelle (pkgName root)
  rootModules <- mapM isabelle (pkgExportedModules root ++ [mainModule])
  mainModule' <- isabelle mainModule
  mainFunction' <- isabelle mainFunction
  case compile_packages rawPackages rootName rootModules mainModule' mainFunction' of
    CR_Errors errs -> reportAndFail errs
    CR_Success prog -> do
      case extern_clashes prog of
        [] -> return ()
        clashes -> reportAndFail (map extern_clash_message clashes)
      let printOpts = pO_Uninit_update (const (optUninit opts)) default_print_opts
          cDir = outputPrefix ++ "c"
          cFile = cDir ++ "/" ++ pkgName root ++ ".c"
      made <- try (createDirectoryIfMissing True cDir) :: IO (Either IOException ())
      case made of
        Left _ -> failWith ("Output path '" ++ outputPrefix ++ "' doesn't exist and couldn't be created")
        Right () -> writeBinaryFile cFile (fromIsabelleString (print_program printOpts prog))
