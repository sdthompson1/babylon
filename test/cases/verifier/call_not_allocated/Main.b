module Main

// The operand of 'return' is a value position, so a (non-ghost) function
// can never return an allocated value. The verifier should know this at
// each call, even if the function's implementation is hidden, and without
// needing an explicit "ensures !allocated(return)".

interface {}

import Imported;
import Test;


// ---------------------------------------------------------------------
// Using a call in a value position: these are all fine

function var_rhs()
{
    var a = empty_array(0);
}

function assign_rhs()
{
    var a: i32[*];
    a = empty_array(0);
}

function return_value(): i32[*]
{
    return empty_array(0);
}

function let_body()
{
    var a = let x = empty_array(0) in x;
}

function match_arm()
{
    var a = match empty_array(0) { case x => x };
}

function in_tuple()
{
    var t = {empty_array(0), 1};
}

function record(): Buffer
{
    // The caller can fill in the initial value, as long as it frees any
    // memory that it allocates.
    var b = initial_buffer(100);
    assert b.limit == 100;
    alloc_array<i32>(b.data, 10);
    free_array<i32>(b.data);
    return b;
}

function record_field()
{
    var d = initial_buffer(100).data;
}

function extern_types()
{
    var h1 = get_handle(1);
    var h2 = get_handle_star(2);
}

function generic<T>()
{
    var m1 = make_nothing<i32[*]>();
    var m2 = make_nothing<T>();
}

function ref_argument()
{
    var a: i32[*];
    var b = resize(a);              // OK, the return value is not allocated
    if sizeof(a) > u64(0) {
        free_array<i32>(a);
    }
}

function in_assert()
{
    assert !allocated(empty_array(0));
    assert sizeof(empty_array(0)) == u64(0);
}


// ---------------------------------------------------------------------
// Things that should still be errors

function ref_argument_leak()
{
    // The return value of 'resize' is not allocated, but that says
    // nothing about the new value of 'a'.
    var a: i32[*];
    var b = resize(a);              // Error, a might still be allocated
}

function allocated_after_call()
{
    var a = empty_array(0);
    alloc_array<i32>(a, 10);        // Error, a is still allocated at the end
}

function ghost_call(ref a: i32[*])
{
    // Ghost functions may return allocated values.
    assert !allocated(ghost_copy(a));   // Error
}
