-- minic-example: prints the hand-written MiniC example programs as C.
--
--   minic-example [--uninit=memset|omit] NAME OUT.c [EXPECTED.txt]
--
-- prints the MiniC program NAME (from minic_examples of MiniCExample.thy,
-- e.g. "example") as C to OUT.c and, if EXPECTED.txt is given, writes its
-- documented stdout there (the text that the lemmas of MiniCExample.thy check
-- the MiniC interpreter against). Before printing, the program is checked
-- for extern C names that clash with mangled names (extern_clashes); each
-- clash is reported and nothing is written. --uninit chooses how the
-- MS_Uninit statement is printed: as a memset to zero (the default) or as
-- nothing. isabelle/minic/check_example.sh runs it. See
-- isabelle/minic/DESIGN.md, sections 3.9, 11.1 and 11.2.
--
-- Exit status: 0 on success, 1 for an unknown program or a clash, 2 for a
-- bad command line, 3 if an exception occurs.

module Babv.MiniCExample (main) where

import Babv.Base
import MiniCExample (minic_examples)
import MiniCPrint (print_program, default_print_opts, pO_Uninit_update, UninitPrint(..),
                   extern_clashes, extern_clash_message)
import System.Environment
import System.Exit
import System.IO

main :: IO ()
main = exitOnException "minic-example" $ do
  args <- getArgs
  case args of
    "--uninit=memset" : rest -> withArgs' UP_Memset rest
    "--uninit=omit" : rest -> withArgs' UP_Omit rest
    _ -> withArgs' UP_Memset args

withArgs' :: UninitPrint -> [String] -> IO ()
withArgs' uninit args =
  case args of
    [name, cPath] | plain name -> printExample uninit name cPath Nothing
    [name, cPath, expectedPath] | plain name -> printExample uninit name cPath (Just expectedPath)
    _ -> do
      hPutStrLn stderr "Usage: minic-example [--uninit=memset|omit] <program> <out.c> [<expected-output.txt>]"
      exitWith (ExitFailure 2)
  where
    plain name = take 1 name /= "-"

printExample :: UninitPrint -> String -> FilePath -> Maybe FilePath -> IO ()
printExample uninit name cPath expectedPath =
  case [ (prog, out) | (n, (prog, out)) <- minic_examples, fromIsabelleString n == name ] of
    [] -> do
      hPutStrLn stderr ("minic-example: unknown MiniC program " ++ name ++ "; known: "
                        ++ unwords [ fromIsabelleString n | (n, _) <- minic_examples ])
      exitWith (ExitFailure 1)
    ((prog, out) : _) -> do
      case extern_clashes prog of
        [] -> return ()
        clashes -> do
          mapM_ (hPutStrLn stderr . ("minic-example: " ++) . fromIsabelleString . extern_clash_message) clashes
          exitWith (ExitFailure 1)
      let opts = pO_Uninit_update (const uninit) default_print_opts
      writeBinaryFile cPath (fromIsabelleString (print_program opts prog))
      case expectedPath of
        Nothing -> return ()
        Just path -> writeBinaryFile path (fromIsabelleString out)
