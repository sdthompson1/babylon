#!/bin/bash

# Simple test script for the Isabelle compiler (babv).
#
# Runs `babv translate` on the test cases in the directories listed
# below, and checks only its success/failure status (not its output).
# For each test a package is made as run_test in test/run_tests.sh makes
# it: package.toml from test/package_template.toml (the root module is the
# main module, with the main function `main`, and the package depends on
# test-support), and the sources linked into src/.
#
# - codegen, parser, renamer, typechecker: the compiler should succeed if
#   the test has no .errors file, and fail if it does.
# - verifier: the Isabelle compiler has no verifier yet, so it should
#   succeed on every test whose root module defines a main function. A
#   test without one is expected to fail: the Isabelle compiler, like
#   `bab compile`, requires main (the generated C program calls it), while
#   the C test suite only verifies these programs and verification fails
#   before main is checked.
#
# Tests that don't behave as expected are listed at the end.
#
# Usage: ./test/isabelle_test.sh [FILTER]
#   (run from the root directory; FILTER restricts to tests whose path
#   contains FILTER)

BABV="build/babv"
CASES_DIR="test/cases"
WORK="${TMPDIR:-/tmp}/isabelle-test"
PKG="$WORK/package"
TIMEOUT=60

FILTER=$1

if ! [ -d $CASES_DIR ]
then
    echo "This script must be run from the root directory of the distribution (as in: ./test/isabelle_test.sh)."
    exit 1
fi

if ! [ -x $BABV ]
then
    echo "$BABV not found; please build the Isabelle compiler first (make babv)."
    exit 1
fi

mkdir -p "$WORK"

NUM_PASS=0
UNEXPECTED=()

run_test()
{
    # $1 is the test folder
    # $2 is the root .b file name (including extension)
    # $3 is "pass" if the compiler is expected to succeed, "fail" otherwise
    # Remaining args are the files or folders of $1 to link into src/
    local folder=$1
    local root_module=$2
    local expected=$3
    shift 3
    local name=$folder/$root_module

    # Make the package
    rm -rf "$PKG"
    mkdir -p "$PKG/src"
    sed -e "s/MODULE_NAME/${root_module%.b}/g" test/package_template.toml > "$PKG/package.toml"
    local filename
    for filename in "$@"
    do
        ln -s "$(pwd)/$folder/$filename" "$PKG/src/"
    done

    XDG_CONFIG_HOME=test/config timeout $TIMEOUT $BABV translate --root "$PKG" --package-path test >/dev/null 2>&1
    local status=$?

    local actual
    case $status in
        0) actual=pass ;;
        1) actual=fail ;;
        124) actual="timeout" ;;
        *) actual="crash (exit status $status)" ;;
    esac

    if [ "$actual" == "$expected" ]
    then
        NUM_PASS=$((NUM_PASS + 1))
    else
        echo "UNEXPECTED: $name: expected $expected, got $actual"
        UNEXPECTED+=("$name")
    fi
}

expected_result()
{
    # $1 is the category (top-level directory name)
    # $2 is the root .b file path
    if [ "$1" == "verifier" ]
    then
        if grep -q "function main" "$2"
        then
            echo pass
        else
            echo fail
        fi
    elif ! [ -e "${2%.b}.errors" ]
    then
        echo pass
    else
        echo fail
    fi
}

run_dir()
{
    # $1 is the category, $2 is the directory
    local category=$1
    local dir=$2

    if [ -e $dir/multi.txt ]
    then
        # Multi-module test: Main.b is the root, and everything in the
        # directory (the other .b files, and the subdirectories, whose
        # files are the modules with dotted names) is linked into src/.
        local root=$dir/Main.b
        if [[ $root =~ $FILTER ]]
        then
            local entries=()
            local f
            for f in $dir/*
            do
                entries+=("$(basename $f)")
            done
            run_test $dir Main.b $(expected_result $category $root) "${entries[@]}"
        fi
    else
        local f
        for f in $dir/*
        do
            if [[ -f $f && $f == *.b && $f =~ $FILTER ]]
            then
                run_test $dir $(basename $f) $(expected_result $category $f) $(basename $f)
            elif [ -d $f ]
            then
                run_dir $category $f
            fi
        done
    fi
}

for category in codegen parser renamer typechecker verifier
do
    run_dir $category $CASES_DIR/$category
done

echo
echo "${NUM_PASS} tests behaved as expected, ${#UNEXPECTED[@]} did not."
if [ ${#UNEXPECTED[@]} -ne 0 ]
then
    echo "Unexpected results:"
    for t in "${UNEXPECTED[@]}"
    do
        echo "  $t"
    done
    exit 1
fi
