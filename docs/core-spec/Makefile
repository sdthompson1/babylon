# Formal definition of the Core language.
#   make         builds build/core-spec.pdf
#   make check   builds, then checks the names quoted from the Isabelle
#                theories, the coverage of constructors, the rule table of
#                appendix A, and the LaTeX log
#   make clean

BUILD = build
PDF   = $(BUILD)/core-spec.pdf
SRC   = $(wildcard *.tex)

all: $(PDF)

$(PDF): $(SRC)
	latexmk -pdf -interaction=nonstopmode -halt-on-error \
	        -outdir=$(BUILD) -jobname=core-spec main.tex

check: $(PDF)
	python3 check/check.py

clean:
	rm -rf $(BUILD)

.PHONY: all check clean
