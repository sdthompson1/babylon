-- Things that every part of the driver needs: the conversion between
-- Haskell strings and the strings of the Isabelle-generated code, files
-- read and written as bytes, and the handler for uncaught exceptions.

module Babv.Base
  ( toIsabelleString
  , fromIsabelleString
  , readBinaryFile
  , writeBinaryFile
  , exitOnException
  ) where

import qualified Str
import Control.Exception
import Data.Bits
import System.Exit
import System.IO

-- Convert between Haskell Chars and the Isabelle-generated Str.Char
-- (which represents a character as 8 booleans, least significant bit first).

makeChar :: Char -> Str.Char
makeChar ch =
  let i = fromEnum ch
  in Str.Char ((i .&. 1) /= 0)
       ((i .&. 2) /= 0)
       ((i .&. 4) /= 0)
       ((i .&. 8) /= 0)
       ((i .&. 16) /= 0)
       ((i .&. 32) /= 0)
       ((i .&. 64) /= 0)
       ((i .&. 128) /= 0)

unmakeChar :: Str.Char -> Char
unmakeChar (Str.Char b0 b1 b2 b3 b4 b5 b6 b7) =
  toEnum $ sum [ if b then n else 0
               | (b, n) <- zip [b0, b1, b2, b3, b4, b5, b6, b7]
                               [1, 2, 4, 8, 16, 32, 64, 128] ]

toIsabelleString :: String -> [Str.Char]
toIsabelleString = map makeChar

fromIsabelleString :: [Str.Char] -> String
fromIsabelleString = map unmakeChar

-- Read a file as raw bytes, one Char (0-255) per byte, with no
-- character-set decoding. (readFile would decode using the locale encoding,
-- producing code points above 255 that makeChar would then truncate.)
-- The whole file is read before the handle is closed.
readBinaryFile :: FilePath -> IO String
readBinaryFile path = withBinaryFile path ReadMode hGetContents'

writeBinaryFile :: FilePath -> String -> IO ()
writeBinaryFile path text = withBinaryFile path WriteMode (\h -> hPutStr h text)

-- Run a main program so that an uncaught exception gives exit status 3
-- (and a message with the program's name). Without this, GHC would exit
-- with status 1, which is also the status of an ordinary failure such as a
-- compile error; the tests could not tell a crash from a failure.
exitOnException :: String -> IO () -> IO ()
exitOnException prog body = body `catch` handler
  where
    handler :: SomeException -> IO ()
    handler e = case fromException e of
      -- exitWith works by throwing an ExitCode exception; let it through.
      Just ec -> throwIO (ec :: ExitCode)
      Nothing -> do
        hPutStrLn stderr (prog ++ ": " ++ displayException e)
        exitWith (ExitFailure 3)
