-- babv ("Babylon verified"): the compiler generated from the Isabelle theories.
-- It has a subset of bab's command line interface (src/main.c).
--
-- Exit status: 0 on success; 1 for every failure the user can cause (a
-- compile error, a bad option, a missing or malformed file); 3 for an
-- uncaught exception.

module Babv.Main (main) where

import Babv.Base
import Babv.Translate
import Babv.Version (versionString)
import MiniCPrint (UninitPrint(..))
import Control.Exception (IOException, catch, displayException)
import Control.Monad (when)
import System.Console.GetOpt
import System.Environment
import System.Exit
import System.IO

data Subcommand
  = CmdHelp
  | CmdTranslate
  | CmdVersion
  | CmdNotAvailable   -- a subcommand that bab has and babv does not
  | CmdUnknown

stringToSubcommand :: String -> Subcommand
stringToSubcommand s = case s of
  "help" -> CmdHelp
  "translate" -> CmdTranslate
  "version" -> CmdVersion
  "compile" -> CmdNotAvailable
  "verify" -> CmdNotAvailable
  "build" -> CmdNotAvailable
  "check-config" -> CmdNotAvailable
  _ -> CmdUnknown

-- ---------------------------------------------------------------------
-- Help

generalHelp :: String -> String
generalHelp prog = unlines
  [ "Usage: " ++ prog ++ " <command> [<options>]"
  , ""
  , "Available commands:"
  , "  translate      Translate a Babylon package to a C file"
  , "  version        Print compiler version"
  , ""
  , "Use '" ++ prog ++ " <command> --help' for help about a specific command."
  , ""
  ]

translateHelp :: String -> String
translateHelp prog = unlines
  [ "Translate a Babylon package to C code (one *.c file for the whole program)."
  , ""
  , "Usage: " ++ prog ++ " translate [<options>]"
  , ""
  , "Options:"
  , "  -r, --root <path>            Specify build root directory (default '.')"
  , "  -p, --package-path <path>    Specify a directory to search for dependency packages"
  , "                               (multiple -p options may be given)"
  , "  -o, --output-path <path>     Set the output path (default: '<build-root>/buildv')"
  , "      --uninit=memset|omit     Whether the unused bytes of a datatype value are set"
  , "                               to zero (memset) or left as they are (omit, the default)."
  , "                               'omit' is more efficient, but may trigger (harmless)"
  , "                               uninitialized-memory warnings on some compilers."
  , ""
  ]

-- Print help on stdout, or a message on stderr and False if the requested subcommand
-- is unknown or unimplemented. "name" is the command as the user wrote it.
printHelpForSubcommand :: String -> Subcommand -> String -> IO Bool
printHelpForSubcommand prog cmd name = case cmd of
  CmdUnknown -> do
    hPutStrLn stderr ("Unknown command: " ++ name)
    hPutStrLn stderr ("Try '" ++ prog ++ " --help' for a list of valid commands.")
    return False
  CmdNotAvailable -> notAvailable prog name
  -- There is nothing specific for 'help help'. Just print the general help.
  CmdHelp -> putStr (generalHelp prog) >> return True
  CmdTranslate -> putStr (translateHelp prog) >> return True
  CmdVersion -> do
    putStr (unlines ["Report the compiler version.", "", "Usage: " ++ prog ++ " version", ""])
    return True

notAvailable :: String -> String -> IO Bool
notAvailable prog name = do
  hPutStrLn stderr ("The '" ++ name ++ "' command is not available in " ++ prog
                    ++ " (the verified compiler).")
  hPutStrLn stderr ("Try '" ++ prog ++ " --help' for a list of valid commands.")
  return False

helpSubcommand :: String -> [String] -> IO Bool
helpSubcommand prog args =
  -- The first argument that is not an option is the 'help' keyword; the
  -- second, if there is one, is the command they want help with.
  case drop 1 (filter (\a -> take 1 a /= "-") args) of
    name : _ -> printHelpForSubcommand prog (stringToSubcommand name) name
    [] -> putStr (generalHelp prog) >> return True

-- ---------------------------------------------------------------------
-- translate

data Flag
  = FlagRoot String
  | FlagPackagePath String
  | FlagOutputPath String
  | FlagUninit String

translateFlags :: [OptDescr Flag]
translateFlags =
  [ Option "r" ["root"] (ReqArg FlagRoot "<path>") ""
  , Option "p" ["package-path"] (ReqArg FlagPackagePath "<path>") ""
  , Option "o" ["output-path"] (ReqArg FlagOutputPath "<path>") ""
  , Option "" ["uninit"] (ReqArg FlagUninit "memset|omit") ""
  ]

addFlag :: TranslateOptions -> Flag -> IO TranslateOptions
addFlag opts flag = case flag of
  FlagRoot path -> case optRoot opts of
    Just _ -> failWith "Build root (-r) can only be specified once"
    Nothing -> return opts { optRoot = Just path }
  FlagPackagePath path -> return opts { optPackagePaths = optPackagePaths opts ++ [path] }
  FlagOutputPath path -> case optOutputPath opts of
    Just _ -> failWith "Only one output path can be specified at a time"
    Nothing -> return opts { optOutputPath = Just path }
  FlagUninit "memset" -> return opts { optUninit = UP_Memset }
  FlagUninit "omit" -> return opts { optUninit = UP_Omit }
  FlagUninit other ->
    failWith ("Invalid --uninit value: " ++ other ++ " (should be 'memset' or 'omit')")

-- args: the command line after the subcommand name.
translateSubcommand :: String -> [String] -> IO Bool
translateSubcommand prog args = do
  let (flags, nonOptions, errors) = getOpt Permute translateFlags args
  case errors of
    e : _ -> failWith (prog ++ ": " ++ takeWhile (/= '\n') e)
    [] -> return ()
  case nonOptions of
    arg : _ -> failWith ("Unexpected argument: " ++ arg)
    [] -> return ()
  opts <- foldlM' addFlag (TranslateOptions Nothing [] Nothing UP_Omit) flags
  translate opts
  return True
  where
    foldlM' _ acc [] = return acc
    foldlM' f acc (x : xs) = f acc x >>= \acc' -> foldlM' f acc' xs

-- ---------------------------------------------------------------------
-- Main program

printVersion :: IO ()
printVersion = putStrLn ("babv " ++ versionString)

main :: IO ()
main = exitOnException "babv" (realMain `catch` ioFailure)
  where
    -- A file that cannot be read or written is the user's to put right.
    ioFailure :: IOException -> IO ()
    ioFailure e = failWith ("babv: " ++ displayException e)

realMain :: IO ()
realMain = do
  useFileSystemEncoding stderr
  prog <- getProgName
  args <- getArgs
  let isHelpFlag a = a == "-h" || a == "--help"
  case args of
    [] -> putStr (generalHelp prog)
    first : rest
      | isHelpFlag first -> putStr (generalHelp prog)
      | first == "-V" || first == "--version" -> printVersion
      | take 1 first == "-" -> do
          hPutStrLn stderr ("Unexpected argument: " ++ first)
          hPutStrLn stderr ("Try '" ++ prog ++ " --help' for help.")
          exitWith (ExitFailure 1)
      | otherwise -> do
          -- first is a subcommand name.
          let cmd = stringToSubcommand first
          -- '-h' or '--help' after a subcommand: handled here, so that the
          -- subcommands do not each have to.
          let helpWanted = any isHelpFlag rest
          success <- case cmd of
            CmdUnknown -> printHelpForSubcommand prog cmd first
            CmdNotAvailable -> notAvailable prog first
            _ | helpWanted -> printHelpForSubcommand prog cmd first
            CmdHelp -> helpSubcommand prog args
            CmdTranslate -> translateSubcommand prog rest
            CmdVersion -> printVersion >> return True
          when (not success) (exitWith (ExitFailure 1))
