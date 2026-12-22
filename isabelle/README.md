This directory contains Isabelle code for a (very early version of) a
verified Babylon compiler. It implements the compiler "front end"
(lexer, parser, module loader and renamer), an elaborator which
converts the input program into a typechecked "Core" language, and a
code generator from Core to MiniC, a small subset of C. The design of
the code generator and the theorems about it are described in
`minic/DESIGN.md`.

The compiler is run through a command named `babv` ("Babylon
verified"): a small Haskell driver (in `driver/`) around the Haskell
code that Isabelle generates from the theories.


# Building

You need [Isabelle](https://isabelle.in.tum.de/) (at the time of
writing I am using Isabelle 2025 for Linux; the `isabelle` executable
is in the `bin` directory of the distribution) and
[GHC](https://www.haskell.org/ghc/) (9.6 is known to work; only the
libraries that come with GHC are used). Both `isabelle` and `ghc` must
be on your `PATH`. Then, from the root of the repository:

```
make babv
```

This runs

```
isabelle export -d isabelle -O build/babv-export -p 3 -x 'Babylon.CodeExport:code/**' Babylon
```

which checks every theory and proof of the session `Babylon` and writes
the generated Haskell modules to `build/babv-export`, and then compiles
them, together with the driver, to the executable `build/babv`. (It
also builds `build/minic-example`, see below.) Checking the proofs takes
a long time; it is only done again when a `.thy` file or `ROOT` has
changed.

`make install-babv` copies `babv` to `/usr/local/bin` (or to
`$PREFIX/bin`, as in `make install-babv PREFIX=$HOME`), and
`make uninstall-babv` removes it.

To check the proofs without building `babv`, run
`isabelle build -d. -v Babylon` in this directory.


# Running

`babv` has the command line of `bab`, the C implementation of the
compiler, restricted to three commands:

```
babv translate [options]
babv help [command]
babv version
```

`babv translate` reads a Babylon package as `bab translate` does (see
`docs/package.md`): the root package is the one whose `package.toml` is
in the build root, and its dependencies are searched for in the
directories given with `-p`, then in the `paths` of the `[packages]`
section of `babylon.toml` (in `$XDG_CONFIG_HOME/babylon`, or in
`$HOME/.config/babylon`; the other sections of that file are not used,
and it need not exist). The options are:

```
  -r, --root <path>            Specify build root directory (default '.')
  -p, --package-path <path>    Specify a directory to search for dependency packages
                               (multiple -p options may be given)
  -o, --output-path <path>     Set the output path (default: '<build-root>/buildv')
      --uninit=memset|omit     Whether the unused bytes of a datatype value are set
                               to zero (memset) or left as they are (omit, the default)
```

For example, from the root of the repository,

```
build/babv translate -r packages/example01-hello -p packages
```

writes `packages/example01-hello/buildv/c/example01-hello.c`.

Differences from `bab translate`:

 - The output is one C file for the whole program,
   `<output-path>/c/<root package name>.c`, not one file per module. It
   contains the C `main` function. The names of the Babylon functions in
   it are the ones described in `docs/c-interface.md`.

 - The root package must have both a `main-module` and a
   `main-function`. A library package, or a package whose `main` is
   written in C, cannot be translated yet.

 - The `[system-packages]` section of `package.toml` is not used
   (`pkg-config` is not run), and `babylon.toml` is not created if it
   does not exist.

 - The error messages are different, and not every error that `bab`
   reports is reported: there is no verifier, and `babv` checks only
   what a compiler has to check.

Nothing is printed on success. The exit status is 0 on success, 1 if
the program has an error or a file is missing or malformed, and 3 if
`babv` itself fails with an exception.

To make an executable, compile the C file with a C compiler together
with the C files of the modules that have `extern` functions, e.g. (for
the example above)

```
gcc -std=c99 packages/example01-hello/buildv/c/example01-hello.c \
    packages/io/src/Console.c
```

(`babv compile`, which would do this, does not exist yet.)


# Testing

`make check-babv` (from the root of the repository) builds `babv` if
necessary and runs:

 - `test/isabelle_test.sh`: `babv translate` on the test cases of the C
   compiler (`test/cases`), checking only whether it succeeds or fails;

 - `test/isabelle_codegen_test.sh`: the tests in `test/cases/codegen`
   are translated, compiled with `gcc`, and run, and their output is
   compared with the expected output;

 - `test/isabelle_package_test.sh`: `babv translate` on the packages of
   `test/package_tests` and on the examples in `packages`;

 - `minic/check_example.sh`: this uses the second executable,
   `build/minic-example`, which prints one of the hand-written MiniC
   programs of `minic/MiniCExample.thy` as C
   (`build/minic-example example example.c example.expected`); the
   script compiles and runs the result and compares its output with the
   expected one.
