#!/bin/bash

# Tests of the Isabelle compiler (babv) on whole packages.
#
# 1. The packages of test/package_tests, which the C compiler's tests run
#    with `bab verify` and `bab compile` (run_package_tests in
#    test/run_tests.sh). Each is copied to a work directory and
#
#      babv translate -p <copy> -p test -r <copy>/root
#
#    is run on it. Only the exit status is checked. What is expected of
#    babv is listed in expected_result below: it differs from what is
#    expected of bab where the root package has no main-function, which
#    babv needs.
#
# 2. The example packages of packages/ that have a main function, and the
#    chess demo:
#
#      babv translate -r packages/<p> -p packages
#
#    must succeed, and gcc -std=c99 -fsyntax-only must accept the C file.
#
# Usage, from the root of the repository, after building the Isabelle
# compiler (make babv; see isabelle/README.md):
#
#   ./test/isabelle_package_test.sh
#
# The files are left in $TMPDIR/isabelle-package-test (default
# /tmp/isabelle-package-test) for inspection. Exit status 0 if every test
# behaves as expected.

set -u

BABV="build/babv"
PACKAGE_TESTS_DIR="test/package_tests"
WORK="${TMPDIR:-/tmp}/isabelle-package-test"
CC="${CC:-gcc}"
TIMEOUT=120

EXAMPLES="example01-hello example02-requires-ensures example03-statements
          example04-casts example05-arrays example06-ghost-forall
          example07-primes example08-refs example09-tuples-records
          example10-datatypes example11-allocated example12-generics
          example13-misc example14-gcd chess"

if ! [ -d $PACKAGE_TESTS_DIR ]; then
    echo "This script must be run from the root directory of the distribution (as in: ./test/isabelle_package_test.sh)."
    exit 1
fi

if ! [ -x $BABV ]; then
    echo "$BABV not found; please build the Isabelle compiler first (make babv)."
    exit 1
fi

rm -rf "$WORK"
mkdir -p "$WORK"

NUM_PASS=0
UNEXPECTED=()

expected_result()
{
    case $1 in
        diamond_import) echo pass ;;
        # the TOML of a dependency does not parse
        bad_toml_syntax) echo fail ;;
        # exported-modules is a string, not an array
        exported_modules_string) echo fail ;;
        # the root package has a main-module but no main-function
        system_package_failure | system_package_math | system_package_success) echo fail ;;
        *) echo unknown ;;
    esac
}

check()
{
    # $1 is the test name, $2 the expected result, $3 the exit status of babv
    local actual
    case $3 in
        0) actual=pass ;;
        1) actual=fail ;;
        124) actual="timeout" ;;
        *) actual="crash (exit status $3)" ;;
    esac
    if [ "$actual" == "$2" ]; then
        NUM_PASS=$((NUM_PASS + 1))
        return 0
    else
        echo "UNEXPECTED: $1: expected $2, got $actual"
        UNEXPECTED+=("$1")
        return 1
    fi
}

for t in $(ls $PACKAGE_TESTS_DIR); do
    expected=$(expected_result $t)
    if [ $expected == unknown ]; then
        echo "UNEXPECTED: $PACKAGE_TESTS_DIR/$t: no expected result in this script"
        UNEXPECTED+=("$PACKAGE_TESTS_DIR/$t")
        continue
    fi
    mkdir "$WORK/$t"
    cp -r $PACKAGE_TESTS_DIR/$t/* "$WORK/$t/"
    XDG_CONFIG_HOME=test/config timeout $TIMEOUT $BABV translate -p "$WORK/$t" -p test -r "$WORK/$t/root" \
        > "$WORK/$t/babv.out" 2>&1
    check $PACKAGE_TESTS_DIR/$t $expected $?
done

for p in $EXAMPLES; do
    XDG_CONFIG_HOME=test/config timeout $TIMEOUT $BABV translate -r packages/$p -p packages -o "$WORK/$p" \
        > "$WORK/$p.babv.out" 2>&1
    if check packages/$p pass $?; then
        if ! $CC -std=c99 -fsyntax-only "$WORK/$p/c/$p.c" > "$WORK/$p.gcc.out" 2>&1; then
            echo "UNEXPECTED: packages/$p: gcc does not accept $WORK/$p/c/$p.c:"
            head -20 "$WORK/$p.gcc.out"
            NUM_PASS=$((NUM_PASS - 1))
            UNEXPECTED+=("packages/$p")
        fi
    else
        cat "$WORK/$p.babv.out"
    fi
done

echo
echo "${NUM_PASS} tests behaved as expected, ${#UNEXPECTED[@]} did not."
if [ ${#UNEXPECTED[@]} -ne 0 ]; then
    echo "Unexpected results:"
    for t in "${UNEXPECTED[@]}"; do
        echo "  $t"
    done
    exit 1
fi
