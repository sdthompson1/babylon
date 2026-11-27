module EmptyArrayCast

// Casting an empty allocatable array to a fixed-size array type with no
// elements (e.g. i32[*] to i32[0]).
//
// The data pointer of an empty allocatable array is NULL, so the generated
// code must not use it as the address of the i32[0] value: in C, even a
// call like memmove(x, NULL, 0) is undefined. (The output of this test is
// the same either way with most C compilers; to see the difference, compile
// the generated C code with -fsanitize=undefined.)
//
// In the other direction (e.g. i32[0] to i32[]), the descriptor that the
// cast creates has a NULL data pointer, as every empty array does.

interface {
    function main();
}

import Test;

// Here the size of T is known only at run time, and both x and r may be
// the result of such a cast.
function copy<T>(x: T): T
    requires !allocated(x);
{
    var y = x;
    return y;
}

function set<T>(ref r: T, v: T)
    requires !allocated(r);
    requires !allocated(v);
{
    r = v;
}

function pair(v: i32[0]): {i32[0], i32}
{
    return {v, 7};
}

function len(a: i32[]): u64
{
    return sizeof(a);
}

function main()
{
    var a: i32[*];
    var b: i32[*,*];

    // Variable declaration, assignment
    var x: i32[0] = a;
    x = a;
    print_u64(sizeof(x));
    var y: i32[0,0] = b;
    print_u64(sizeof(y).1);

    // Function arguments, by value and by reference
    var z: i32[0] = copy<i32[0]>(a);
    print_u64(sizeof(z));
    set<i32[0]>(a, x);
    print_u64(sizeof(a));
    var p = pair(a);
    print_i32(p.1);

    // And back again
    print_u64(len(x));
    print_u64(len(pair(a).0));
}
