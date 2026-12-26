-- A reader for the subset of TOML that we currently support.

module Babv.Toml
  ( Value(..)
  , Table
  , TomlError(..)
  , parseToml
  , readTomlFile
  , lookupTable
  , lookupString
  , lookupStringOr
  , lookupStringArray
  ) where

import Babv.Base
import Control.Exception (try)
import Data.Char (chr, isAscii, isAlphaNum, isDigit, isHexDigit, digitToInt)
import System.IO.Error (isDoesNotExistError)

-- TOML values.
data Value
  = String String
  | Integer Integer
  | Bool Bool
  | Array [Value]
  | Table Table
  deriving (Eq, Show)

-- TOML tables, as (key,value) pairs, in the order the keys appear in the file.
type Table = [(String, Value)]

data TomlError = TomlError Int String   -- line number (from 1), message
  deriving (Eq, Show)

-- Parser input: the rest of the text and the number of its first line.
data Input = Input String Int

-- Parser result: either an error, or a value of type a.
type Parse a = Either TomlError a

err :: Int -> String -> Parse a
err line msg = Left (TomlError line msg)

-- Parse a TOML file (represented as a text string).
parseToml :: String -> Parse Table
parseToml text = document (Input text 1) [] [] []

-- Main document parsing function (called from parseToml).
-- 'inp0' is the remaining input.
-- 'current' is the current header (the path that new key/value lines go to).
-- 'headers' is the paths of tables that have had a [header] so far (used for checking duplicates).
-- 'root' is the document contents (root TOML table) parsed so far.
document :: Input -> [String] -> [[String]] -> Table -> Parse Table
document inp0 current headers root =
  case skipBlank inp0 of
    Input [] _ -> Right root
    Input ('[' : '[' : _) line -> err line "arrays of tables ([[...]]) are not supported"
    Input ('[' : rest) line -> do
      (path, inp1) <- keyPath (skipSpace (Input rest line))
      inp2 <- case skipSpace inp1 of
        Input (']' : rest2) l -> Right (Input rest2 l)
        Input _ l -> err l "expected ']' at the end of a table header"
      inp3 <- endOfLine inp2
      if path `elem` headers
        then err line ("table [" ++ showPath path ++ "] is defined twice")
        else do
          root' <- declareTable line path root
          document inp3 path (path : headers) root'
    inp@(Input _ line) -> do
      (path, inp1) <- keyPath inp
      inp2 <- case skipSpace inp1 of
        Input ('=' : rest) l -> Right (skipSpace (Input rest l))
        Input _ l -> err l "missing ="
      (v, inp3) <- value inp2
      inp4 <- endOfLine inp3
      root' <- insertValue line (current ++ path) v root
      document inp4 current headers root'

showPath :: [String] -> String
showPath [] = ""
showPath [k] = k
showPath (k : ks) = k ++ "." ++ showPath ks

-- Skip spaces and tabs.
skipSpace :: Input -> Input
skipSpace (Input (c : rest) line) | c == ' ' || c == '\t' = skipSpace (Input rest line)
skipSpace inp = inp

-- Skip spaces, tabs, line ends and comments.
skipBlank :: Input -> Input
skipBlank (Input (c : rest) line)
  | c == ' ' || c == '\t' || c == '\r' = skipBlank (Input rest line)
  | c == '\n' = skipBlank (Input rest (line + 1))
  | c == '#' = skipBlank (Input (dropWhile (/= '\n') rest) line)
skipBlank inp = inp

-- After a table header or a key/value pair, nothing but a comment may
-- follow on the line.
endOfLine :: Input -> Parse Input
endOfLine inp =
  case skipSpace inp of
    Input [] line -> Right (Input [] line)
    Input ('\n' : rest) line -> Right (Input rest (line + 1))
    Input ('\r' : '\n' : rest) line -> Right (Input rest (line + 1))
    Input ('#' : rest) line -> endOfLine (Input (dropWhile (/= '\n') rest) line)
    Input _ line -> err line "unexpected text at the end of the line"

-- Parse one key, possibly dotted, for example: a.b."c d"
-- Returns the list of string components of the key, and the remaining input.
keyPath :: Input -> Parse ([String], Input)
keyPath inp = do
  (k, inp1) <- simpleKey inp
  case skipSpace inp1 of
    Input ('.' : rest) line -> do
      (ks, inp2) <- keyPath (skipSpace (Input rest line))
      Right (k : ks, inp2)
    _ -> Right ([k], inp1)

-- Parse a simple key (e.g. a or "b c")
simpleKey :: Input -> Parse (String, Input)
simpleKey (Input ('"' : rest) line) = basicString (Input rest line)
simpleKey (Input ('\'' : rest) line) = literalString (Input rest line)
simpleKey (Input text line) =
  case span isBareKeyChar text of
    ([], _) -> err line "expected a key"
    (k, rest) -> Right (k, Input rest line)

isBareKeyChar :: Char -> Bool
isBareKeyChar c = isAscii c && (isAlphaNum c || c == '_' || c == '-')

-- Parse a value (right-hand-side of an "=")
value :: Input -> Parse (Value, Input)
value (Input ('"' : '"' : '"' : rest) line) = do
  (s, inp) <- multiLineBasicString (afterOpening (Input rest line))
  Right (String s, inp)
value (Input ('\'' : '\'' : '\'' : rest) line) = do
  (s, inp) <- multiLineLiteralString (afterOpening (Input rest line))
  Right (String s, inp)
value (Input ('"' : rest) line) = do
  (s, inp) <- basicString (Input rest line)
  Right (String s, inp)
value (Input ('\'' : rest) line) = do
  (s, inp) <- literalString (Input rest line)
  Right (String s, inp)
value (Input ('[' : rest) line) = do
  (vs, inp) <- arrayItems (Input rest line)
  Right (Array vs, inp)
value (Input ('{' : _) line) = err line "inline tables are not supported"
value (Input text line) =
  case span isWordChar text of
    ([], _) -> err line "expected a value"
    ("true", rest) -> Right (Bool True, Input rest line)
    ("false", rest) -> Right (Bool False, Input rest line)
    (word, rest) ->
      case integer word of
        Just n -> Right (Integer n, Input rest line)
        Nothing -> err line ("unsupported value: " ++ word
                             ++ " (only strings, decimal integers, booleans and arrays are supported)")

-- The characters of a value that is not a string or an array (this covers
-- the floats and dates that are rejected).
isWordChar :: Char -> Bool
isWordChar c = isAscii c && (isAlphaNum c || c `elem` "+-_.:")

integer :: String -> Maybe Integer
integer ('+' : ds) = digits ds
integer ('-' : ds) = negate <$> digits ds
integer ds = digits ds

-- Decimal digits, with single underscores between them; no leading zero.
digits :: String -> Maybe Integer
digits ds
  | null ds || not (isDigit (head ds)) = Nothing
  | head ds == '0' && length ds > 1 = Nothing
  | otherwise = go 0 ds
  where
    go n [] = Just n
    go n ('_' : c : rest) | isDigit c = go (n * 10 + toInteger (digitToInt c)) rest
    go n (c : rest) | isDigit c = go (n * 10 + toInteger (digitToInt c)) rest
    go _ _ = Nothing

-- The items of an array, after its '['. Line ends and comments may come
-- between the items, and a comma may follow the last one.
arrayItems :: Input -> Parse ([Value], Input)
arrayItems inp =
  case skipBlank inp of
    Input (']' : rest) line -> Right ([], Input rest line)
    Input [] line -> err line "unterminated array"
    inp1 -> do
      (v, inp2) <- value inp1
      case skipBlank inp2 of
        Input (',' : rest) line -> do
          (vs, inp3) <- arrayItems (Input rest line)
          Right (v : vs, inp3)
        Input (']' : rest) line -> Right ([v], Input rest line)
        Input [] line -> err line "unterminated array"
        Input _ line -> err line "expected ',' or ']' in an array"

-- A basic string, after its opening quote.
basicString :: Input -> Parse (String, Input)
basicString (Input text line) = go text
  where
    go [] = err line "unterminated string"
    go ('\n' : _) = err line "unterminated string"
    go ('"' : rest) = Right ([], Input rest line)
    go ('\\' : rest) = do
      (c, rest') <- escape line rest
      cons c rest'
    go (c : rest) = cons c rest
    cons c rest = do
      (s, inp) <- go rest
      Right (c : s, inp)

-- An escape sequence, after its backslash.
escape :: Int -> String -> Parse (Char, String)
escape line [] = err line "unterminated string"
escape line (c : rest) =
  case c of
    'b' -> Right ('\b', rest)
    't' -> Right ('\t', rest)
    'n' -> Right ('\n', rest)
    'f' -> Right ('\f', rest)
    'r' -> Right ('\r', rest)
    '"' -> Right ('"', rest)
    '\\' -> Right ('\\', rest)
    'u' -> unicode 4
    'U' -> unicode 8
    _ -> err line ("invalid escape sequence in a string: \\" ++ [c])
  where
    unicode n =
      let (hex, rest') = splitAt n rest
          code = foldl (\a d -> a * 16 + digitToInt d) 0 hex
      in if length hex == n && all isHexDigit hex
            && (code < 0xD800 || (code > 0xDFFF && code <= 0x10FFFF))
           then Right (chr code, rest')
           else err line "invalid \\u escape sequence in a string"

-- A literal string, after its opening quote.
literalString :: Input -> Parse (String, Input)
literalString (Input text line) =
  case break (\c -> c == '\'' || c == '\n') text of
    (s, '\'' : rest) -> Right (s, Input rest line)
    _ -> err line "unterminated string"

-- A line end directly after the opening quotes of a multi-line string is
-- not part of the string.
afterOpening :: Input -> Input
afterOpening (Input ('\n' : rest) line) = Input rest (line + 1)
afterOpening (Input ('\r' : '\n' : rest) line) = Input rest (line + 1)
afterOpening inp = inp

-- The closing quotes of a multi-line string, after the first three: one or
-- two more quotes belong to the string.
closing :: Char -> Input -> (String, Input)
closing q (Input text line) =
  let (more, rest) = span (== q) (take 2 text)
  in (more, Input (rest ++ drop 2 text) line)

-- A multi-line basic string, after its opening quotes.
multiLineBasicString :: Input -> Parse (String, Input)
multiLineBasicString (Input text line0) = go text line0
  where
    go [] _ = err line0 "unterminated multi-line string"
    go ('"' : '"' : '"' : rest) line = Right (closing '"' (Input rest line))
    go ('\\' : rest) line
      | lineEndingBackslash rest =
          -- a backslash at the end of a line: the line end and the white
          -- space that follows it are left out
          let (blank, rest') = span (`elem` " \t\r\n") rest
          in go rest' (line + length (filter (== '\n') blank))
      | otherwise = do
          (c, rest') <- escape line rest
          cons c rest' line
    go ('\n' : rest) line = cons '\n' rest (line + 1)
    go (c : rest) line = cons c rest line
    cons c rest line = do
      (s, inp) <- go rest line
      Right (c : s, inp)
    lineEndingBackslash rest =
      case dropWhile (`elem` " \t\r") rest of
        '\n' : _ -> True
        _ -> False

-- A multi-line literal string, after its opening quotes.
multiLineLiteralString :: Input -> Parse (String, Input)
multiLineLiteralString (Input text line0) = go text line0
  where
    go [] _ = err line0 "unterminated multi-line string"
    go ('\'' : '\'' : '\'' : rest) line = Right (closing '\'' (Input rest line))
    go ('\n' : rest) line = cons '\n' rest (line + 1)
    go (c : rest) line = cons c rest line
    cons c rest line = do
      (s, inp) <- go rest line
      Right (c : s, inp)

-- Given [a.b.c], make sure that the table exists - creating it and the tables
-- above it as needed.
declareTable :: Int -> [String] -> Table -> Parse Table
declareTable _ [] table = Right table
declareTable line (k : ks) table =
  case lookup k table of
    Nothing -> do
      sub <- declareTable line ks []
      Right (table ++ [(k, Table sub)])
    Just (Table sub) -> do
      sub' <- declareTable line ks sub
      Right (replace k (Table sub') table)
    Just _ -> err line ("key '" ++ k ++ "' is already defined, and is not a table")

-- Insert a value into a table, at the given path from the root.
insertValue :: Int -> [String] -> Value -> Table -> Parse Table
insertValue _ [] _ table = Right table
insertValue line [k] v table =
  case lookup k table of
    Nothing -> Right (table ++ [(k, v)])
    Just _ -> err line ("key '" ++ k ++ "' is defined twice")
insertValue line (k : ks) v table =
  case lookup k table of
    Nothing -> do
      sub <- insertValue line ks v []
      Right (table ++ [(k, Table sub)])
    Just (Table sub) -> do
      sub' <- insertValue line ks v sub
      Right (replace k (Table sub') table)
    Just _ -> err line ("key '" ++ k ++ "' is already defined, and is not a table")

replace :: String -> Value -> Table -> Table
replace k v = map (\(k', v') -> if k' == k then (k', v) else (k', v'))


-- ---------------------------------------------------------------------
-- Reading the files

-- Read and parse a TOML file. Returns Nothing if the file does not exist. Any other
-- failure ends the run (failWith), with openError for a file that cannot be read.
readTomlFile :: (FilePath -> String) -> FilePath -> IO (Maybe Table)
readTomlFile openError filename = do
  r <- try (readTextFile filename)
  case r of
    Left e
      | isDoesNotExistError e -> return Nothing
      | otherwise -> failWith (openError filename)
    Right text ->
      case parseToml text of
        Left (TomlError line msg) ->
          failWith ("Error while parsing " ++ filename ++ ": line " ++ show line ++ ": " ++ msg)
        Right table -> return (Just table)

-- Get the table at a given key. Returns Nothing if the key is missing or is not a table.
lookupTable :: String -> Table -> Maybe Table
lookupTable key table =
  case lookup key table of
    Just (Table t) -> Just t
    _ -> Nothing

-- Get the string at a given key. Fails the run (failWith) if the key is missing
-- or not a string.
lookupString :: FilePath -> Table -> String -> IO String
lookupString filename table key =
  case lookup key table of
    Just (String s) -> return s
    _ -> failWith (filename ++ ": '" ++ key ++ "' missing or invalid")

-- As lookupString, but returns `dflt` instead of crashing, if the key is missing
-- or not a string.
lookupStringOr :: String -> Table -> String -> String
lookupStringOr dflt table key =
  case lookup key table of
    Just (String s) -> s
    _ -> dflt

-- Get the array of strings at a given key. Returns [] if the key is missing, or
-- ends the run (failWith) if it isn't an array or some element isn't a string.
lookupStringArray :: FilePath -> Table -> String -> IO [String]
lookupStringArray filename table key =
  case lookup key table of
    Nothing -> return []
    Just (Array items) -> mapM item items
    Just _ -> failWith (filename ++ ": '" ++ key ++ "' has incorrect type (should be array)")
  where
    item (String s) = return s
    item _ = failWith (filename ++ ": invalid string found in array")
