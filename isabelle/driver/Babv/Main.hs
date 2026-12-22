-- babv: the driver of the Isabelle-generated compiler.
--
--   babv [--uninit=memset|omit] [-o out.c] Root.b Other.b ...
--
-- runs the whole pipeline (front end, elaboration, link, normalisation,
-- ghost erasure, match compilation, the size check and the code generator),
-- then checks the generated MiniC program for extern C names that clash
-- with mangled names (extern_clashes) and, if -o was given, prints it as C
-- to the file. Without -o it only reports success or failure. A module
-- argument is either "Name=path", giving the module name explicitly (e.g.
-- "A.B.C=dir/C.b"), or just "path", in which case the name is the file
-- name without its directories and suffix. See isabelle/minic/DESIGN.md,
-- section 11.
--
-- Exit status: 0 on success, 1 if compilation fails, 2 for a bad command
-- line, 3 if an exception occurs (e.g. a file could not be read).

module Babv.Main (main) where

import Babv.Base
import CodeExport (run_compiler)
import CompileModules (CompileResult(..))
import MiniCPrint (print_program, default_print_opts, pO_Uninit_update, UninitPrint(..),
                   extern_clashes, extern_clash_message)
import System.Environment
import System.Exit
import System.IO

-- Convert a filename to a Babylon module name: strip any leading directory
-- components, then strip any suffix (e.g. "dir/Foo.b" becomes "Foo").
moduleName :: FilePath -> String
moduleName path =
  let base = reverse (takeWhile (\c -> c /= '/' && c /= '\\') (reverse path))
  in takeWhile (/= '.') base

parseArg :: String -> (String, FilePath)
parseArg arg =
  case break (== '=') arg of
    (name, '=' : path) -> (name, path)
    _ -> (moduleName arg, arg)

usage :: IO a
usage = do
  hPutStrLn stderr "Usage: babv [--uninit=memset|omit] [-o <out.c>] [Name=]<RootModule.b> [[Name=]<OtherModule.b> ...]"
  exitWith (ExitFailure 2)

-- The options: the MS_Uninit printing mode, the output file (if any), and
-- the module arguments.
data Options = Options { optUninit :: UninitPrint, optOutput :: Maybe FilePath, optFiles :: [String] }

parseOptions :: [String] -> Options -> IO Options
parseOptions args opts =
  case args of
    [] -> return opts
    "--uninit=memset" : rest -> parseOptions rest opts { optUninit = UP_Memset }
    "--uninit=omit" : rest -> parseOptions rest opts { optUninit = UP_Omit }
    "-o" : path : rest -> parseOptions rest opts { optOutput = Just path }
    ('-' : _) : _ -> usage
    file : rest -> parseOptions rest opts { optFiles = optFiles opts ++ [file] }

compilerMain :: Options -> IO ()
compilerMain opts = do
  let namedFiles = map parseArg (optFiles opts)
  contents <- mapM (readBinaryFile . snd) namedFiles
  let modules = zipWith (\(n, _) c -> (toIsabelleString n, toIsabelleString c))
                        namedFiles contents
  case run_compiler modules of
    CR_Errors errs -> do
      mapM_ (hPutStrLn stderr . fromIsabelleString) errs
      exitWith (ExitFailure 1)
    CR_Success prog -> do
      case extern_clashes prog of
        [] -> return ()
        clashes -> do
          mapM_ (hPutStrLn stderr . fromIsabelleString . extern_clash_message) clashes
          exitWith (ExitFailure 1)
      case optOutput opts of
        Nothing -> putStrLn "Success"
        Just path -> do
          let popts = pO_Uninit_update (const (optUninit opts)) default_print_opts
          writeBinaryFile path (fromIsabelleString (print_program popts prog))

main :: IO ()
main = exitOnException "babv" $ do
  args <- getArgs
  opts <- parseOptions args (Options UP_Memset Nothing [])
  if null (optFiles opts) then usage else compilerMain opts
