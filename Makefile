# Available make targets:
#
# Building:
#
#   `make`, `make all`, or `make release` -- build the compiler
#      executable as `build/bab`
#
#   `make debug` -- build a debug executable as `build/bab.debug`
#
#
# Installing:
#
#   `make install` -- install the `bab` command to /usr/local/bin/
#      (PREFIX variable also supported, e.g. use `make install
#      PREFIX=$HOME` to install in $HOME/bin)
#
#   `make uninstall` -- removes the installed `bab` command if present
#      (PREFIX variable also supported -- see above)
#
#
# The verified compiler (`babv`):
#
#   None of these is part of `make all`: they need Isabelle 2025
#   (`isabelle`) and GHC (`ghc`) on the PATH. See isabelle/README.md.
#
#   `make babv` -- checks the Isabelle theories (isabelle/), exports the
#      Haskell code generated from them to `build/babv-export`, and
#      compiles it with the driver (isabelle/driver/) to `build/babv`.
#      Also builds `build/minic-example`, a small program used by
#      `make check-babv`. The first run checks every proof, which takes
#      a long time; after that the theories are only rechecked when a
#      `.thy` file or isabelle/ROOT has changed.
#
#   `make install-babv` -- install the `babv` command to /usr/local/bin/
#      (PREFIX variable also supported, as for `make install`)
#
#   `make uninstall-babv` -- removes the installed `babv` command if
#      present (PREFIX variable also supported)
#
#   `make check-babv` -- run the tests of `babv` (needs gcc; see the
#      rule below for the scripts it runs)
#
#
# Demos/Examples:
#
#   `make chess` -- builds the chess demo (requires libsdl).
#
#   `make verify-chess` -- runs the verifier on the chess demo (in case
#      you want to see what running the verifier looks like). You'll
#      (probably) need all three of z3, cvc5 and vampire installed for
#      this to work properly.
#
#
# Cleaning:
#
#   `make clean` -- removes all files built by this Makefile.
#
#   `make mostlyclean` -- same as `make clean` except that
#      packages/*/build folders (created by `make packages`
#      or `make chess`) and packages/*/buildv folders (created
#      by `babv translate`) are left in place.
#
#
# Testing:
#
#   `make check` -- run the most important compiler self-tests.
#      (Note: the tests assume that the commands "z3", "cvc5" and "vampire"
#      are all available. The tests do *not* use your usual babylon.toml config
#      file, but a hard coded one in test/config/babylon/babylon.toml.)
#
#   `make check-valgrind` -- runs the same tests that `make check` would,
#      but using Valgrind. This checks for memory leaks but is somewhat
#      slower than `make check`.
#
#   `make packages` -- builds and verifies all Babylon packages
#      present in the `packages` folder. Requires libsdl2. Slow.
#
#   `make check-all` -- runs all of `make check`, `make check-valgrind`
#      and `make packages`. Very slow, but worth running occasionally
#      (e.g. before a major release) -- preferably with a `make clean`
#      beforehand -- to make sure everything still builds and works
#      properly.
#
#   (There are other options for finer-grained testing e.g.
#   `make main-tests filter=Quantifiers` or `make sequence-tests` etc.
#   Read the code for more details, especially the makefile rules below
#   and the test/run_tests.sh script.)
#
#
# Coverage Checks:
#
#   `make cover` -- build the compiler in coverage mode (creating
#      output `build/bab.coverage`) and run the same tests that
#      `make check` would, but in coverage mode. Requires gcov installed.
#      Test coverage statistics will be printed to stdout and detailed
#      results will appear in the `gcov` directory.
#
#   `make incr-cover` -- Incremental coverage. Re-runs tests and
#      adds results to existing coverage stats. `flags` may be used,
#      e.g. `make incr-coverage flags="-m Arith" will re-run only
#      "main tests" with Arith in their name.


# Compiler settings
CC := gcc
CFLAGS := -std=c11 -pedantic -Wall -Wextra -Wno-unused-parameter -Wno-strict-prototypes -Werror -MMD -MP
DEBUG_CFLAGS := -g
RELEASE_CFLAGS := -O3
COVERAGE_CFLAGS := --coverage
LIBS := -lsqlite3

# Output binary name
BINARY_NAME := bab
DEBUG_EXE := build/$(BINARY_NAME).debug
RELEASE_EXE := build/$(BINARY_NAME)
COVERAGE_EXE := build/$(BINARY_NAME).coverage

# Install location
PREFIX := /usr/local

# The verified compiler (babv)
ISABELLE := isabelle
GHC := ghc
BABV_NAME := babv
BABV_EXE := build/$(BABV_NAME)
MINIC_EXAMPLE_EXE := build/minic-example
BABV_EXPORT_DIR := build/babv-export
BABV_EXPORT_STAMP := build/babv-export.stamp
BABV_VERSION_HS := build/babv-gen/Babv/Version.hs
BABV_THYS := isabelle/ROOT $(wildcard isabelle/*/*.thy)
BABV_DRIVER_SRCS := $(wildcard isabelle/driver/Babv/*.hs)
BABV_GHC_FLAGS := -O -XStrictData -i$(BABV_EXPORT_DIR) -iisabelle/driver -ibuild/babv-gen \
	-outputdir build/babv-obj

# File patterns
SRCS := $(wildcard src/*.c)
DEBUG_OBJS := $(patsubst src/%.c,build/debug/%.o,$(SRCS))
RELEASE_OBJS := $(patsubst src/%.c,build/release/%.o,$(SRCS))
COVERAGE_OBJS := $(patsubst src/%.c,build/coverage/%.o,$(SRCS))
DEBUG_DEPS := $(patsubst src/%.c,build/debug/%.d,$(SRCS))
RELEASE_DEPS := $(patsubst src/%.c,build/release/%.d,$(SRCS))
COVERAGE_DEPS := $(patsubst src/%.c,build/coverage/%.d,$(SRCS))

# Phony targets
.PHONY: all debug release cover incr-cover \
	mostlyclean clean \
	check check-valgrind check-all test test-valgrind test-all \
	main-tests main-tests-valgrind \
	sequence-tests sequence-tests-valgrind \
	package-tests package-tests-valgrind \
	packages \
	chess verify-chess \
	install uninstall \
	babv install-babv uninstall-babv check-babv

# Default build
all: release

# Include dependency files if they exist
-include $(DEBUG_DEPS) $(RELEASE_DEPS) $(COVERAGE_DEPS)


#
# Debug Rules
#
debug: $(DEBUG_EXE)

$(DEBUG_EXE): $(DEBUG_OBJS)
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(DEBUG_CFLAGS) $(DEBUG_OBJS) $(LIBS) -o $(DEBUG_EXE)

build/debug/%.o: src/%.c
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) -MF $(patsubst src/%.c,build/debug/%.d,$<) $(DEBUG_CFLAGS) -c $< -o $@


#
# Release Rules
#
release: $(RELEASE_EXE)

$(RELEASE_EXE): $(RELEASE_OBJS)
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(RELEASE_CFLAGS) $(RELEASE_OBJS) $(LIBS) -o $(RELEASE_EXE)

build/release/%.o: src/%.c
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) -MF $(patsubst src/%.c,build/release/%.d,$<) $(RELEASE_CFLAGS) -c $< -o $@


#
# Coverage Rules
#
cover: $(COVERAGE_EXE)
	rm -fr gcov
	mkdir gcov
	rm -f build/coverage/*.gcda
	ln -sf ../test gcov/
	ln -sf ../src gcov/
	cd gcov; ./test/run_tests.sh -c ../build/bab.coverage -msp
	cd gcov; gcov -o ../build/coverage ../src/*.c

incr-cover: $(COVERAGE_EXE)
	cd gcov; ./test/run_tests.sh -c ../build/bab.coverage $(flags)
	cd gcov; gcov -o ../build/coverage ../src/*.c

$(COVERAGE_EXE): $(COVERAGE_OBJS)
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(COVERAGE_CFLAGS) $(COVERAGE_OBJS) $(LIBS) -o $(COVERAGE_EXE)

build/coverage/%.o: src/%.c
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) -MF $(patsubst src/%.c,build/coverage/%.d,$<) $(COVERAGE_CFLAGS) -c $< -o $@


#
# Install and Uninstall
#

install: $(RELEASE_EXE)
	install -d $(PREFIX)/bin
	install -m755 $(RELEASE_EXE) $(PREFIX)/bin/$(BINARY_NAME)

uninstall:
	rm -f $(PREFIX)/bin/$(BINARY_NAME)


#
# The verified compiler (babv)
#

babv: $(BABV_EXE) $(MINIC_EXAMPLE_EXE)

# Check the theories and export the generated Haskell code. The old export
# is removed first, so that no module of an earlier export stays behind.
# (-p 3 drops the directories Babylon.CodeExport/code/export1 from the
# names of the exported files.)
$(BABV_EXPORT_STAMP): $(BABV_THYS)
	@mkdir -p $(@D)
	rm -rf $(BABV_EXPORT_DIR)
	$(ISABELLE) export -d isabelle -O $(BABV_EXPORT_DIR) -p 3 -x 'Babylon.CodeExport:code/**' Babylon
	touch $@

# The version string is written in one place, src/version.h.
$(BABV_VERSION_HS): src/version.h
	@mkdir -p $(@D)
	sed -n 's/^#define VERSION_STRING \(".*"\)$$/module Babv.Version (versionString) where\nversionString :: String\nversionString = \1/p' $< > $@

# -XStrictData: without it, the source locations that the generated parser
# computes are kept as unevaluated thunks for the whole run.
$(BABV_EXE): $(BABV_EXPORT_STAMP) $(BABV_DRIVER_SRCS) $(BABV_VERSION_HS)
	$(GHC) $(BABV_GHC_FLAGS) -main-is Babv.Main -o $@ isabelle/driver/Babv/Main.hs
	@touch $@

# The printer of the hand-written MiniC examples (isabelle/minic/check_example.sh).
# It shares the object files of babv, so it is built after it.
$(MINIC_EXAMPLE_EXE): $(BABV_EXE)
	$(GHC) $(BABV_GHC_FLAGS) -main-is Babv.MiniCExample -o $@ isabelle/driver/Babv/MiniCExample.hs
	@touch $@

install-babv: $(BABV_EXE)
	install -d $(PREFIX)/bin
	install -m755 $(BABV_EXE) $(PREFIX)/bin/$(BABV_NAME)

uninstall-babv:
	rm -f $(PREFIX)/bin/$(BABV_NAME)

check-babv: $(BABV_EXE) $(MINIC_EXAMPLE_EXE)
	test/isabelle_test.sh
	test/isabelle_codegen_test.sh
	test/isabelle_package_test.sh
	isabelle/minic/check_example.sh
	@echo "All babv tests passed!"


#
# Clean Rules
#
mostlyclean:
	rm -rf build gcov test/output_tmp

clean: mostlyclean
	rm -rf packages/*/build packages/*/buildv


#
# Tests
#

check: main-tests sequence-tests package-tests
	@echo "All tests passed!"

check-valgrind: main-tests-valgrind sequence-tests-valgrind package-tests-valgrind

check-all: check check-valgrind packages
	@echo "All tests passed!"

# 'test' is a synonym for 'check'
test: check
test-valgrind: check-valgrind
test-all: check-all


# Rules for running subsets of the tests:
main-tests: $(RELEASE_EXE)
	test/run_tests.sh -m $(filter)

main-tests-valgrind: $(RELEASE_EXE)
	test/run_tests.sh -vm $(filter)

sequence-tests: $(RELEASE_EXE)
	test/run_tests.sh -s

sequence-tests-valgrind: $(RELEASE_EXE)
	test/run_tests.sh -vs

package-tests: $(RELEASE_EXE)
	test/run_tests.sh -p

package-tests-valgrind: $(RELEASE_EXE)
	test/run_tests.sh -vp

packages: $(RELEASE_EXE)
	cd packages; ./verify_packages.sh


#
# Chess Example
#

chess: $(RELEASE_EXE)
	cd packages; ../$(RELEASE_EXE) compile -p . -r chess
	@echo "Build successful!"
	@echo "To run the chess example, cd into packages/chess"
	@echo "and then type: ./build/bin/chess"

verify-chess: $(RELEASE_EXE)
	cd packages; ../$(RELEASE_EXE) verify -p . -r chess
