#!/bin/bash

# End-to-end test of the Isabelle compiler's code generator
# (isabelle/minic/DESIGN.md, section 11).
#
# For every test program in test/cases/codegen (single .b files, and the
# multi.txt directories with Main.b as the root, exactly as
# isabelle_test.sh enumerates them), and for each way of printing the
# MiniC MS_Uninit statement (memset and omit, see DESIGN.md 11.2):
#
#   1. the Isabelle compiler (babv translate) compiles the program to a
#      single .c file. The package of the test is made as run_test in
#      test/run_tests.sh makes it: package.toml from
#      test/package_template.toml, and the sources linked into src/; the
#      module Test comes from the package test/test-support-0.1;
#   2. the .c file is compiled with gcc -std=c99 -Wall -Wextra -pedantic
#      -Werror plus the -Wno-... flags of test/config/babylon/babylon.toml
#      (which the C compiler's own tests need too) and the three unused-name
#      warnings disabled (see NOWARN below), at -O0 and at -O2, and
#      linked against test/test-support-0.1/src/Test.c; in the omit mode
#      gcc's uninitialised-use warnings are disabled (a variant's unused
#      payload bytes are copied without ever being written, which is what
#      the memset mode exists to avoid);
#   3. the executable is run; it must exit with status 0, print nothing
#      on stderr, and print on stdout exactly the test's .output file with
#      the // comments stripped (as run_test in test/run_tests.sh does).
#
# With --leak-check there is a fourth step:
#
#   4. the executable is run again under valgrind, which must find no
#      error and no block that is still allocated at exit (of any kind:
#      definitely, indirectly or possibly lost, or still reachable).
#
# This is the test beside the theorem that the generated program does not
# leak (DESIGN.md section 8): the theorem is about the MiniC program and
# models of the extern functions, the test about the C program and
# Test.c. It is off by default (it needs valgrind and takes several times
# as long).
#
# Usage, from the root of the repository, after building the Isabelle
# compiler (make babv; see isabelle/README.md):
#
#   ./test/isabelle_codegen_test.sh [--leak-check] [FILTER]
#
# FILTER restricts the run to the tests whose path contains it. The files
# of each test are left in $TMPDIR/isabelle-codegen-test (default
# /tmp/isabelle-codegen-test) for inspection. Exit status 0 if every test
# passes.

set -u

BABV="build/babv"
CASES_DIR="test/cases/codegen"
TEST_C="test/test-support-0.1/src/Test.c"
WORK="${TMPDIR:-/tmp}/isabelle-codegen-test"
CC="${CC:-gcc}"
TIMEOUT=120
# The -Wno-... flags of babylon.toml, plus the three unused-name warnings:
# the generator declares a MiniC variable for every Core local and
# parameter, whether or not it is ever read (the elaborator's call@@tmp of
# a procedure call, a shadowed let variable, the tag of a match whose arms
# are all wildcards, a parameter the Babylon function ignores), and it does
# no dead-variable analysis (DESIGN.md 11.3).
NOWARN=(-Wno-overflow -Wno-div-by-zero -Wno-stringop-overread
        -Wno-unused-variable -Wno-unused-but-set-variable -Wno-unused-parameter)

LEAK_CHECK=0
if [ "${1:-}" = "--leak-check" ]; then
    LEAK_CHECK=1
    shift
fi
VALGRIND="${VALGRIND:-valgrind}"
VALGRIND_TIMEOUT=600

FILTER=${1:-}

if ! [ -d $CASES_DIR ]; then
    echo "This script must be run from the root directory of the distribution (as in: ./test/isabelle_codegen_test.sh)."
    exit 1
fi

if ! [ -x $BABV ]; then
    echo "$BABV not found; please build the Isabelle compiler first (make babv)."
    exit 1
fi

if [ $LEAK_CHECK -eq 1 ] && ! command -v "$VALGRIND" > /dev/null; then
    echo "--leak-check needs valgrind ($VALGRIND not found)."
    exit 1
fi

mkdir -p "$WORK"
rm -rf "$WORK"/*
PKG="$WORK/package"

NUM_PASS=0
FAILED=()

fail() {
    echo "FAILED: $*"
}

# Compile the support code once (not with -Werror: it is not ours).
if ! $CC -std=c99 -O2 -c -o "$WORK/Test.o" "$TEST_C"; then
    echo "Cannot compile $TEST_C"
    exit 1
fi

run_test()
{
    # $1 is the test folder, $2 the root .b file name (including
    # extension); remaining args are the files or folders of $1 to link
    # into src/.
    local folder=$1
    local root_module=$2
    shift 2
    local name=$folder/$root_module
    local output=$folder/${root_module%.b}.output
    local base=${root_module%.b}
    local ok=1
    local mode

    sed -e 's# *//.*##' "$output" > "$WORK/$base.expected"

    # Make the package
    rm -rf "$PKG"
    mkdir -p "$PKG/src"
    sed -e "s/MODULE_NAME/$base/g" test/package_template.toml > "$PKG/package.toml"
    local filename
    for filename in "$@"; do
        ln -s "$(pwd)/$folder/$filename" "$PKG/src/"
    done

    for mode in memset omit; do
        local c="$WORK/$base-$mode.c"
        if ! XDG_CONFIG_HOME=test/config timeout $TIMEOUT $BABV translate "--uninit=$mode" \
               --root "$PKG" --package-path test --output-path "$PKG/out" \
               > "$WORK/$base-$mode.compiler.out" 2>&1; then
            fail "$name ($mode): the Isabelle compiler failed:"
            cat "$WORK/$base-$mode.compiler.out"
            ok=0
            continue
        fi
        # The output is named after the package (package_template.toml).
        mv "$PKG/out/c/test-binary.c" "$c"
        local warn=(-Wall -Wextra -pedantic -Werror "${NOWARN[@]}")
        if [ "$mode" = omit ]; then
            warn+=(-Wno-uninitialized -Wno-maybe-uninitialized)
        fi
        local opt
        for opt in -O0 -O2; do
            local exe="$WORK/$base-$mode$opt"
            if ! $CC -std=c99 $opt "${warn[@]}" -o "$exe" "$c" "$WORK/Test.o" > "$exe.gcc.out" 2>&1; then
                fail "$name ($mode, $opt): gcc failed:"
                head -20 "$exe.gcc.out"
                ok=0
                continue
            fi
            timeout $TIMEOUT "$exe" > "$exe.stdout" 2> "$exe.stderr"
            local status=$?
            if [ $status -ne 0 ]; then
                fail "$name ($mode, $opt): exit status $status"
                ok=0
            fi
            if [ -s "$exe.stderr" ]; then
                fail "$name ($mode, $opt): stderr is not empty:"
                head -5 "$exe.stderr"
                ok=0
            fi
            if ! diff -u "$WORK/$base.expected" "$exe.stdout" > "$exe.diff"; then
                fail "$name ($mode, $opt): stdout differs from $output:"
                head -20 "$exe.diff"
                ok=0
            fi
            if [ $LEAK_CHECK -eq 1 ]; then
                # -q: valgrind prints only errors, so an empty log and
                # status 0 mean that no block was left.
                timeout $VALGRIND_TIMEOUT "$VALGRIND" -q --leak-check=full --show-leak-kinds=all \
                    --errors-for-leak-kinds=all --error-exitcode=99 \
                    "$exe" > /dev/null 2> "$exe.valgrind"
                status=$?
                if [ $status -ne 0 ] || [ -s "$exe.valgrind" ]; then
                    fail "$name ($mode, $opt): valgrind (exit status $status):"
                    head -20 "$exe.valgrind"
                    ok=0
                fi
            fi
        done
    done

    if [ $ok -eq 1 ]; then
        NUM_PASS=$((NUM_PASS + 1))
    else
        FAILED+=("$name")
    fi
}

run_dir()
{
    local dir=$1
    if [ -e $dir/multi.txt ]; then
        local root=$dir/Main.b
        if [[ $root =~ $FILTER ]]; then
            local entries=()
            local f
            for f in $dir/*; do
                entries+=("$(basename $f)")
            done
            run_test $dir Main.b "${entries[@]}"
        fi
    else
        local f
        for f in $dir/*; do
            if [[ -f $f && $f == *.b && $f =~ $FILTER ]]; then
                run_test $dir $(basename $f) $(basename $f)
            elif [ -d $f ]; then
                run_dir $f
            fi
        done
    fi
}

run_dir $CASES_DIR

echo
echo "${NUM_PASS} tests passed, ${#FAILED[@]} failed."
if [ ${#FAILED[@]} -ne 0 ]; then
    echo "Failed tests:"
    for t in "${FAILED[@]}"; do
        echo "  $t"
    done
    exit 1
fi
