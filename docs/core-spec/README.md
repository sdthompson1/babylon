This folder contains a formal specification for the "Core" intermediate language,
as defined in the Isabelle version of the Babylon compiler.

**Everything in this folder (except this README) is entirely AI-written, and has not
been checked for accuracy.** It has been provided simply because it was fairly quick
and easy to get the AI to write it, and it may have some use to someone.

The document might be useful for people who are reading the Isabelle
code and want a slightly higher-level guide to what all the definitions and theorems
are doing. It might also be the basis for a future formal definition of the Babylon
language. (Right now, only Core is covered, but if a formal description of the
"desugaring" process from Babylon to Core was added, then that would be enough to
formally define what any Babylon program means. Whether that is the best approach
for doing such a thing is another question.)

The document is *not* aimed at end users -- the language reference, and the
example programs provided, would be a better resource for learning the language.

The document is written in LaTeX. To make a PDF version, run "make" in this
directory. `latexmk`, and a LaTeX install (with appropriate packages) are required.
Output is sent to `build/core-spec.pdf`. Note that this Makefile is *not* part of
the main Makefile at the top level of the distribution; it has to be run
separately (because not everyone will have LaTeX installed, and most people won't
want to read the document anyway).
