# Verified Babylon compiler (work in progress)

This directory contains Isabelle code for (an early version of) a
verified Babylon compiler. It implements a front end (lexer, parser,
module loader and renamer), an elaborator which converts the input
program into a formally defined "Core" language, and a code generator
from Core to MiniC (a small subset of C). The code generator is proven
to preserve the semantics of the original Core program, and some
meta-theorems about Core (e.g. type soundness) are proved as well.

The verified compiler can be compiled (by way of Haskell) into an
executable, `babv` (Babylon verified), which can then be used to
generate C code from a given Babylon package (and its dependencies).

Due to the semantic preservation theorem (`compile_modules_correct`),
the `babv` compiler's output can be reasonably trusted, but it is
important to understand that it has not been 100% proven to be
correct. For example, there could still be bugs in the unverified
parts of the compiler (e.g. the front end, the MiniC printer, or the
Haskell driver code); there might be unintended errors in the
specifications or definitions used (e.g. the Core, Babylon or MiniC
language definitions); there might be bugs in the `ghc` or `gcc`
compilers used to compile `babv` or its output; and so on. Any Babylon
program must also link to "extern functions" (externally written C
code) to do I/O, and those extern functions might contain bugs, or
might not conform to the expectations placed upon them by the Babylon
compiler (which are not fully documented currently, except by way of
the Isabelle definitions, e.g. `extern_rep`, which are not exactly
easy to read).


# Building

To build `babv`, you need [Isabelle](https://isabelle.in.tum.de/) and
[GHC](https://www.haskell.org/ghc/). (Isabelle 2025 for Linux, and GHC
9.6, are known to work. No external libraries or other dependencies
are required.) Both `isabelle` and `ghc` must be on your PATH.

Run `make babv` to build the `babv` executable. More specifically,
this command will:
 - Run `isabelle export`, which checks every theory and proof of the
   `Babylon` session, and writes generated Haskell code to
   `build/babv-export`.
    - Be aware that checking the proofs takes a long time, and
      requires a lot of RAM (probably at least 16 GB).
 - Run `ghc` to compile the generated Haskell code, together with a
   "driver" program (in `driver/Babv/`), to make the `babv`
   executable.
 - It also compiles a small `minic-example` executable which is used
   by some of the test cases.

You can also run:
 - `make install-babv` to copy `babv` to `/usr/local/bin` (or to
   `$PREFIX/bin`, as in `make install-babv PREFIX=$HOME`);
 - `make uninstall-babv` to remove the installed `babv`;
 - `make check-babv` to run `babv`'s tests.
 - `isabelle build -d. -v Babylon` (in this directory) to check the
   proofs without building `babv`.


# Running

`babv` has the same command line interface as `bab` (see its own
documentation), but currently only the `babv translate` subcommand is
supported.

There are some differences between `babv` and `bab`, as follows:

 - The default output path is `buildv` instead of `build` (this is to
   avoid outputs from the two compilers getting confused).

 - The compiler generates one C file for the whole program,
   `<output-path>/c/<root package name>.c`, instead of one C file per
   module.

 - There is no `babv compile` (which would run the C compiler on the
   output for you) yet. The output must be compiled manually. There is
   also no verifier yet.

 - The Babylon root package must be an executable program (with a
   `main-module` and a `main-function`); compiling a standalone
   library is not supported.

 - `babv` sometimes stops early before reporting all errors (i.e. it
   might not report all the same errors that `bab` does), and the
   error messages themselves are different.

 - There are some (unintended) differences in which Babylon programs
   are accepted by either compiler; see "Known differences between
   `babv` and `bab`" below.

To try out `babv`, you can compile example 1 ("hello") with the
following commands:

```
babv translate -r packages/example01-hello -p packages
gcc -std=c99 packages/example01-hello/buildv/c/example01-hello.c packages/io/src/Console.c
```

Then run `./a.out` and you should see "Hello, world!".


# Testing

You can run the test cases with `make check-babv` (from the root of
the repository). This builds `babv` (if it is not built yet) and then
runs:

 - `test/isabelle_test.sh`: Runs `babv translate` on every test case
   in `test/cases/`, and checks that the compiler either succeeds or
   fails, as expected for each case.
    - On failure, the error messages are *not* checked (the test case
      ".errors" files are the expected errors from `bab`; for `babv`,
      there is no "expected" file to compare against yet).

 - `test/isabelle_codegen_test.sh`: Runs `babv translate` for every
   test in `test/cases/codegen/`, compiles each result with `gcc`, and
   runs it. The output is checked against the expected output (which
   is identical for the `bab` and `babv` compilers).

 - `test/isabelle_package_test.sh`: Runs `babv translate` on the
   packages of `test/package_tests` and on the examples in `packages`.

 - `minic/check_example.sh`: This uses the second executable,
   `build/minic-example`, to print out some of the example MiniC
   programs from `minic/MiniCExample.thy`, and then compiles and runs
   them to make sure their output is as expected. The point of this is
   to act as a smoke test on the MiniC semantics (MiniC's semantics
   are formally defined in Isabelle, but since this is a definition,
   nothing can prove that it is correct; instead, we run a few MiniC
   example programs and confirm that their output is what we expect).


# Known differences between babv and bab

There are currently some minor differences between what `babv` and
`bab` accept, as follows.

Array casts in `if` expressions: Apparently, `babv` rejects `if c then
p else x`, where one of `p` or `x` is `i32[]` and the other is
`i32[3]`, but `bab` accepts it.

Empty angle brackets: for example, given a generic identity function
`id`, `bab` seems to allow `id<>(100)` (inferring it to mean
`id<i32>(100)`), but Isabelle rejects it.

Refining contracts in the implementation: `bab` allows the `requires`
and `ensures` contracts to differ between interface and
implementation. (The implementation can have a weaker precondition,
and a stronger postcondition.) `babv` allows this as well, and it does
parse and typecheck the implementation contracts, but then it just
ignores them in favour of the interface contracts.

It is not yet decided how these will be resolved (either `bab` or
`babv`, or possibly both, will change in each case), but the long-term
goal is to try to make both compilers accept exactly the same set of
programs (and give them the same meaning).


# Design documents (AI-written)

A description and formal definition of the "Core" language can be found
in `docs/core-spec`.

A description of the design of the code generator and its theorems can
be found in `minic/DESIGN.md`.

Beware, both are AI-written and have not been checked for mistakes.
