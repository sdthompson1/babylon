module Imported

// None of the (non-ghost) functions here have the postcondition
// "ensures !allocated(return)". It should not be needed; see Main.b.

interface {
    // Returns an array (which can only be empty)
    function empty_array(x: i32): i32[*];

    // Returns a record containing an allocatable array, alongside some
    // normal values
    type Buffer = {data: i32[*], limit: i32, name: u8[10]};
    function initial_buffer(limit: i32): Buffer
        ensures return.limit == limit;

    // Returns an extern type, for which there might be several different
    // non-allocated values
    extern type Handle (allocated);
    extern type HandleStar (allocated*);
    function get_handle(n: i32): Handle;
    function get_handle_star(n: i32): HandleStar;

    // Generic function
    datatype Maybe<a> = Nothing | Just(a);
    function make_nothing<T>(): Maybe<T>;

    // Function with a 'ref' argument
    function resize(ref a: i32[*]): i32[*];

    // Ghost function. This one *can* return an allocated value.
    ghost function ghost_copy(a: i32[*]): i32[*];
}

import Test;

function empty_array(x: i32): i32[*]
{
    var a: i32[*];
    return a;
}

function initial_buffer(limit: i32): Buffer
    ensures return.limit == limit;
{
    var b: Buffer;
    b.limit = limit;
    return b;
}

extern function lookup_handle(n: i32): Handle;
    ensures !allocated(return);

extern function lookup_handle_star(n: i32): HandleStar;
    ensures !allocated(return);

function get_handle(n: i32): Handle
{
    return lookup_handle(n);
}

function get_handle_star(n: i32): HandleStar
{
    return lookup_handle_star(n);
}

function make_nothing<T>(): Maybe<T>
{
    return Nothing;
}

function resize(ref a: i32[*]): i32[*]
{
    if sizeof(a) == u64(0) {
        alloc_array<i32>(a, 10);
    }
    var result: i32[*];
    return result;
}

ghost function ghost_copy(a: i32[*]): i32[*]
{
    return a;
}
