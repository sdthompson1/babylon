-- Miscellaneous helper functions used throughout the "babv" driver.
--
-- The driver uses two kinds of String:
--  1) A "byte string" is a sequence of bytes from 0-255, represented as
--     Chars. This is used for the contents of source files, the
--     generated C code, and any strings passed to or from Isabelle.
--  2) A "text string" is a normal String composed of Unicode characters.
--     This is what the Haskell libraries expect, and is used for filenames
--     and command line arguments.
-- "textToBytes" and "bytesToText" convert between the two. These use the
-- file system encoding, in which every byte sequence can be decoded and
-- encoded back again unchanged.

module Babv.Base
  ( toIsabelleString
  , fromIsabelleString
  , textToBytes
  , bytesToText
  , readBinaryFile
  , readTextFile
  , writeBinaryFile
  , useFileSystemEncoding
  , failWith
  , exitOnException
  ) where

import qualified Str
import Control.Exception
import Data.Bits
import Foreign.C.String (peekCAStringLen, withCAStringLen)
import qualified GHC.Foreign
import GHC.IO.Encoding (getFileSystemEncoding)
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

-- Convert a byte string to Isabelle's format, and back again.
toIsabelleString :: String -> [Str.Char]
toIsabelleString = map makeChar

fromIsabelleString :: [Str.Char] -> String
fromIsabelleString = map unmakeChar

-- Convert text strings to byte strings, and back again, using the
-- filesystem encoding.
textToBytes :: String -> IO String
textToBytes text = do
  enc <- getFileSystemEncoding
  GHC.Foreign.withCStringLen enc text peekCAStringLen

bytesToText :: String -> IO String
bytesToText bytes = do
  enc <- getFileSystemEncoding
  withCAStringLen bytes (GHC.Foreign.peekCStringLen enc)

-- Make a handle (stderr) write text strings as the bytes they came from.
-- This allows a file name to be printed exactly as it is on disk, whatever the locale.
useFileSystemEncoding :: Handle -> IO ()
useFileSystemEncoding h = getFileSystemEncoding >>= hSetEncoding h

-- Read a file as raw bytes, one Char (0-255) per byte, with no
-- character-set decoding. (readFile would decode using the locale encoding,
-- producing code points above 255 that makeChar would then truncate.)
-- The whole file is read before the handle is closed.
readBinaryFile :: FilePath -> IO String
readBinaryFile path = withBinaryFile path ReadMode hGetContents'

-- Read a file whose strings are used as filenames (e.g. a TOML file), as a
-- text string.
readTextFile :: FilePath -> IO String
readTextFile path = readBinaryFile path >>= bytesToText

-- Write a byte string to a file, as raw bytes.
writeBinaryFile :: FilePath -> String -> IO ()
writeBinaryFile path text = withBinaryFile path WriteMode (\h -> hPutStr h text)

-- Print the given message to stderr, then exit with status 1. Used for
-- errors that the user can put right (e.g. compile errors, bad command line
-- syntax, missing or malformed file).
failWith :: String -> IO a
failWith msg = do
  hPutStrLn stderr msg
  exitWith (ExitFailure 1)

-- Run a main program so that an uncaught exception gives exit status 3
-- (and a message with the program's name). Without this, GHC would exit
-- with status 1, which is also the status of an ordinary failure such as a
-- compile error; the tests would then be unable to tell a crash from a failure.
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
