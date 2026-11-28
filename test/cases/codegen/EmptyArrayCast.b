module EmptyArrayCast

// The language allows zero-sized arrays, e.g. i32[0].

// This test checks that correct code is generated for such arrays, including
// when casting back and forth from descriptors (T[] or T[*] types).

interface {
    function main();
}

import Test;

// T might be a zero-sized type, e.g. i32[0]
function copy<T>(x: T): T
    requires !allocated(x);
{
    var y = x;
    return y;
}

// T might be a zero-sized type, e.g. i32[0]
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
