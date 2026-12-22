-- Things that every part of the driver needs: the conversion between
-- Haskell strings and the strings of the Isabelle-generated code, files
-- read and written as bytes, and the two ways the driver ends a failed run.
--
-- Two kinds of String occur in the driver. A "byte string" has one Char
-- (0-255) per byte: the contents of a source file, the generated C, and
-- every string given to or returned by the generated code. A "text string"
-- is what the Haskell libraries use for file names and command line
-- arguments: bytes decoded with the file system encoding, in which every
-- byte sequence can be decoded and encoded back unchanged. textToBytes and
-- bytesToText convert between the two.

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

-- A byte string as a string of the generated code, and back.
toIsabelleString :: String -> [Str.Char]
toIsabelleString = map makeChar

fromIsabelleString :: [Str.Char] -> String
fromIsabelleString = map unmakeChar

-- The bytes of a text string (a file name, a command line argument, a
-- string of a TOML file) in the file system encoding, and back.
textToBytes :: String -> IO String
textToBytes text = do
  enc <- getFileSystemEncoding
  GHC.Foreign.withCStringLen enc text peekCAStringLen

bytesToText :: String -> IO String
bytesToText bytes = do
  enc <- getFileSystemEncoding
  withCAStringLen bytes (GHC.Foreign.peekCStringLen enc)

-- Make a handle (stderr) write text strings as the bytes they came from:
-- a file name is printed exactly as it is on disk, whatever the locale.
useFileSystemEncoding :: Handle -> IO ()
useFileSystemEncoding h = getFileSystemEncoding >>= hSetEncoding h

-- Read a file as raw bytes, one Char (0-255) per byte, with no
-- character-set decoding. (readFile would decode using the locale encoding,
-- producing code points above 255 that makeChar would then truncate.)
-- The whole file is read before the handle is closed.
readBinaryFile :: FilePath -> IO String
readBinaryFile path = withBinaryFile path ReadMode hGetContents'

-- Read a file whose strings are used as file names (a TOML file): as a
-- text string.
readTextFile :: FilePath -> IO String
readTextFile path = readBinaryFile path >>= bytesToText

writeBinaryFile :: FilePath -> String -> IO ()
writeBinaryFile path text = withBinaryFile path WriteMode (\h -> hPutStr h text)

-- End the run because of something the user can put right (a compile
-- error, a bad option, a missing or malformed file): the message on stderr,
-- exit status 1.
failWith :: String -> IO a
failWith msg = do
  hPutStrLn stderr msg
  exitWith (ExitFailure 1)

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
