-- Read the package search path (packages.paths) out of the compiler's config file
-- (babylon.toml). Other entries in the file are ignored for now.

module Babv.Config
  ( configPackagePaths
  ) where

import Babv.Base
import Babv.Toml
import System.Environment (lookupEnv)

-- Where the file is: $XDG_CONFIG_HOME/babylon/babylon.toml, or
-- $HOME/.config/babylon/babylon.toml if XDG_CONFIG_HOME is not set.
configFileName :: IO FilePath
configFileName = do
  xdg <- lookupEnv "XDG_CONFIG_HOME"
  base <- case xdg of
    Just dir -> return dir
    Nothing -> do
      home <- lookupEnv "HOME"
      case home of
        Just dir -> return (dir ++ "/.config")
        Nothing -> failWith "Error: HOME environment variable is not defined."
  return (base ++ "/babylon/babylon.toml")

-- The package search path of the configuration file. Empty if there is no
-- file (unlike the C compiler, babv does not create one).
configPackagePaths :: IO [FilePath]
configPackagePaths = do
  filename <- configFileName
  conf <- readTomlFile ("Error: Failed to read config file: " ++) filename
  case conf >>= lookupTable "packages" of
    Nothing -> return []
    Just packages -> lookupStringArray filename packages "paths"
