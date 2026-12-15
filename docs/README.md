
This folder contains documentation for the current version of the
Babylon language, and its prototype compiler (written in C).

Note that the language specification is still evolving and will very
likely change, in non-backwards-compatible ways, in the future. Users
are advised to wait until "v1.0" before doing any serious work with
the language.

 - [compiler.md](compiler.md) is the manual for the compiler.

 - [lang-ref.md](lang-ref.md) is a language reference manual for Babylon.

 - [package.md](package.md) describes the "package system" used by the compiler.

 - [c-interface.md](c-interface.md) describes how to interface between C and Babylon code.

 - [core-spec](core-spec) is a formal definition of Core, the typed
   intermediate language of the Isabelle version of the compiler
   (`isabelle/`): its syntax, typing rules, evaluation rules, modules
   and linking, and the statements of the theorems proved about it. It
   is a LaTeX document, transcribed by hand from the Isabelle theories
   at the commit named on its title page. Run `make` in that folder to
   build `build/core-spec.pdf` (this needs `latexmk` and a TeX Live
   installation), and `make check` to check the names and rules of the
   document against the theories.

See also the [packages](../packages) folder for examples of the language in action.
