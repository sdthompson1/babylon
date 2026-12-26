-- Implements the "translate" subcommand, which translates a Babylon program
-- (more specifically, a root package and its dependencies) into a single C file.
--
-- package.toml is loaded from the build root (-r option), and its dependencies
-- are loaded from the search path (-p options, then [packages.paths] from
-- babylon.toml). Each package is converted to an Isabelle RawPackage,
-- including all the modules (.b files) under its src/ directory. (The module
-- files are read lazily only when the Isabelle code looks at them, courtesy
-- of unsafeInterleaveIO.)
--
-- The Isabelle compile_packages function is then called. (It is given the
-- root package's main module, plus all its exported modules, if any, as the starting
-- points for the compilation.) This runs the full pipeline: front end (parsing, lexing, renaming),
-- elaboration, link, normalization, ghost erasure, match compilation, size
-- check, and finally the code generator. If that is successful, we then run
-- the extern name clash check (extern_clashes) and the MiniC printer
-- (print_program). The output is written to <output-path>/c/<root package name>.c.
-- See also isabelle/minic/DESIGN.md, section 11.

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

-- Convert a text string (a name from package.toml, or a filename) to Isabelle format.
isabelle :: String -> IO [Str.Char]
isabelle text = toIsabelleString <$> textToBytes text

-- Convert our Package structure to Isabelle's RawPackage.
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

-- Print Isabelle's error messages to stderr, one per line, and then exit with status 1.
reportAndFail :: [[Str.Char]] -> IO a
reportAndFail messages = do
  mapM_ (\m -> bytesToText (fromIsabelleString m) >>= hPutStrLn stderr) messages
  exitWith (ExitFailure 1)

-- The entry point for the "translate" subcommand.
translate :: TranslateOptions -> IO ()
translate opts = do
  configPaths <- configPackagePaths
  let rootPrefix = maybe "" addTrailingSlash (optRoot opts)
      searchPath = map addTrailingSlash (optPackagePaths opts ++ configPaths)
      outputPrefix = maybe (rootPrefix ++ "buildv/") addTrailingSlash (optOutputPath opts)
  (root, packages) <- loadRootPackageAndDependencies rootPrefix searchPath
  (mainModule, mainFunction) <- case (pkgMainModule root, pkgMainFunction root) of
    (Just m, Just f) -> return (m, f)
    _ -> failWith (rootPrefix ++ "package.toml: this compiler does not (yet) support library packages: "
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
