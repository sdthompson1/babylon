
# The "Babylon" programming language

**Babylon** is a new programming language with support for formal
verification. It is an imperative, low-level language, with C-like
syntax and semantics, and without garbage collection, but with support
for `requires`, `ensures` and other verification features, checked by
SMT solvers.

Compared to other similar languages (such as SPARK, Verus, Dafny, and
others), Babylon's main design goal is to keep the language as small
and simple as possible. Advanced features, such as typeclasses/traits,
object orientation, or exceptions, are deliberately omitted. The idea
is that it should be possible to write down a formal semantics for the
language in only a few pages, and it should be feasible for one person
to write a formally verified compiler based on that semantics (using
AI assistance to help write the proofs). The author is currently
working on such a compiler, written in Isabelle.


# Current Status

 - An initial prototype implementation, written in C, has been
   completed. Preliminary [documentation](docs) is available.

    - This is enough for a proof of concept for the language, although
      it is not ready for production use yet. For example:
       - some important features (such as recursion) are not yet
         implemented;
       - bugs may be present;
       - the author reserves the right to change the language definition
         in non-backwards-compatible ways.

      Users are therefore advised to wait until v1.0 before doing any
      serious work with the language.

 - The planned next step is to write a formally verified
   implementation in Isabelle. This will include:
    - a formalization of the static and dynamic semantics of the language;
    - a type soundness theorem;
    - a code generator (along with a proof that the compiled
      code has the same semantics as the original program);
    - a verifier (along with a proof that if all generated verification
      conditions are met, then the program is sound, in some precise
      sense).

   Work on this is currently underway, and will be completed perhaps
   some time in 2028--9. (As of December 2026, the type soundness and
   code generator proofs are completed, but the Isabelle verifier is
   not yet started.)


# Examples

Here is a simple example of a Babylon program:

    module Prime

    interface {
        // Define what is meant by a prime number.
        ghost function is_prime(n: i32): bool
        {
            return n >= 2 &&
                forall (i: i32) 2 <= i < n ==> n % i != 0;
        }

        // Declare an executable function which will check whether a
        // given number is prime.
        // Note the "ensures" condition which means that the compiler
        // will verify that the function meets its specification, i.e.,
        // it returns true if and only if `is_prime(n)` is true.
        function check_if_prime(n: i32): bool
            ensures return <==> is_prime(n);
    }

    // This is the implementation of "check_is_prime".
    // (This is not the fastest way to detect prime numbers by
    // any means, but it is simple and easy to verify.)
    function check_if_prime(n: i32): bool
        ensures return <==> is_prime(n);
    {
        if n < 2 {
            return false;
        }

        var i: i32 = 2;
        while i < n
            invariant 2 <= i <= n;
            invariant forall (j: i32) 2 <= j < i ==> n % j != 0;
            decreases ~i;
        {
            if n % i == 0 {
                return false;
            }
            i = i + 1;
        }

        return true;
    }

Further examples can be found in the [packages](packages) folder of
this repository. Some highlights:

 - [Example07.b](packages/example07-primes/src/Example07.b) is a more
   efficient prime number calculator using the Sieve of Eratosthenes.

 - [Example14.b](packages/example14-gcd/src/Example14.b) implements
   Euclid's algorithm for finding the greatest common divisor of two
   numbers.

 - [chess](packages/chess) implements a simple interactive chess game.
   This uses [SDL](https://www.libsdl.org/) to do the graphics and
   mouse input.

![](packages/chess/screenshot.png)

*A screenshot of the chess demo. The Babylon compiler verifies that
this program cannot crash at runtime (or at least, the parts written
in Babylon cannot crash -- the program does also include C code which
is unverified). We do not verify functional correctness, i.e. that the
rules of chess are correctly implemented -- but perhaps that could be
a future project!*


# Building/Installing

This section describes how to build `bab`, the current (unverified) C
implementation of the Babylon compiler.

A Linux machine, with the `gcc` and `make` commands and the
`libsqlite3` library, is required.

To build the compiler you can simply run "make". An executable file
`build/bab` will appear.

If you want to use the verifier, you will need to make sure that at
least one (and preferably at least 2--3) of the commands `z3`, `cvc5`,
`vampire` or `alt-ergo` are available on your system. (I personally
use the first three from that list.) You might be able to get
pre-built binaries at the following links:
[z3](https://github.com/Z3Prover/z3/releases),
[cvc5](https://cvc5.github.io/downloads.html),
[vampire](https://github.com/vprover/vampire/releases),
[alt-ergo](https://alt-ergo.ocamlpro.com/). Otherwise they can be
built from source. Put the binaries into your search path somewhere.

The first time the `bab` command is run, it will scan the `PATH` to
see which SMT solvers are installed, and create an appropriate config
file in `$HOME/.config/babylon/babylon.toml`. Therefore, install any
required SMT solvers before running `bab` for the first time. You can
also edit the config file manually, and/or run `bab check-config` to
verify that the config is correct.

You can also run `make check` to run a suite of compiler self-tests.
(Note: the tests require both `pkg-config` and `zlib` to be installed,
although these are not needed by the compiler itself.)

For instructions on how to use the compiler, check the [docs](docs)
folder, and/or look at the `example` directories under
[packages](packages) (reading these in numerical order will provide a
tutorial of sorts).


# Verified implementation in Isabelle

This section describes `babv`, the (partially) verified Isabelle
implementation of Babylon. Currently this includes:

 - A formal definition of a "Core" language (defined by giving an
   interpreter for it), together with some metatheory (e.g. a type
   soundness theorem).
 - An elaborator from Babylon's abstract syntax to Core (not verified,
   although we do prove that when the elaborator succeeds, it
   generates well-typed Core).
 - A code generator that takes a Core program and produces "MiniC" (a
   subset of C) for it, together with a proof that the semantics of
   the original Core program is preserved.
 - A front-end (lexer, parser, etc.), a "MiniC printer" (which
   converts MiniC to actual compilable C code), and a Haskell driver
   program, all unverified.

To build these you need Isabelle 2025 (`isabelle`) and GHC (`ghc`) on
your PATH. Run `make babv` to check the Isabelle proofs and create the
`build/babv` executable. So far, only `babv translate` (which turns a
Babylon program into an equivalent C program) works. (`babv verify`, a
fully proven-correct verifier, will be the next major piece of work.)
You can also run `make check-babv` to run `babv`'s tests.

There are currently some (minor) known differences between `bab` and
`babv`. See [isabelle/README.md](isabelle/README.md) for details.


# Further Info

There is a [project website](https://www.solarflare.org.uk/babylon)
containing some additional info about the project.


# AI Usage

The bulk of the original C prototype (src/) was written by hand,
between 2023 and 2024. Some later work was done using Claude (in
particular, after Claude Code came out in 2025), although the C
codebase is still mostly human-written at this point.

The Isabelle implementation (isabelle/) is a different matter. This
was started in 2025, and although some early parts (e.g. the parser
and lexer) were written by hand, the majority of the Isabelle codebase
is, by now, fully written by Claude. In particular, the (very long)
code generator proofs are entirely Claude's work. I do still carefully
review the Isabelle definitions and important theorem statements, to
make sure they say what I want them to, but I usually don't bother
reading the proofs -- after all, it doesn't particularly matter how a
proof was done, as long as the statement is what we want, and the
proof is accepted by Isabelle. I do also sometimes edit Claude's code
comments for clarity and conciseness.

The documentation (docs/) is mostly hand-written (I think AI is still
not good at writing), with perhaps one or two AI-written parts. The
exception is docs/core-spec, which was mostly an experiment in
allowing Claude to write a large specification document all by itself.

It has certainly been interesting to see the progress in AI models (as
I write this at the end of 2026). In 2025, Claude was "quite good" at
Isabelle work, but sometimes it would get stuck and need help from me
to complete a proof. (This was a bit like the "blind leading the
blind", because I am certainly no Isabelle expert, but I do understand
mathematics and proofs, so sometimes I could supply the mathematical
insights, and Claude the Isabelle knowledge, and together we would be
able to complete a proof.) By late 2026, the models had become good
enough to work completely autonomously -- for example, the "codegen"
folder (approx 90,000 lines of Isabelle code) was written almost
entirely by Claude, with barely any guidance from me. (I would never
have been able to do anything like that without AI help.) I wonder
what the next year (2027) will bring -- perhaps I will ask Claude to
write a verifier, with soundness proof, and see what it comes up with!


# Disclaimer

For the avoidance of doubt: this project is currently considered an
experimental prototype, not a fully working system, and is provided
WITHOUT WARRANTY OF ANY KIND.


# Contact

I can be contacted by email at: stephen (at) solarflare.org.uk.
