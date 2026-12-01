module ViewAlias

// Sharing inside one record (isabelle/minic/DESIGN.md, section 12.6).
//  - f: a by-value parameter of incomplete type i32[] that is a view of one
//    field of a record, next to a 'ref' to another field of the same record.
//  - g: two 'ref's into disjoint parts of the same record.
//  - h: a view of one element of an array of arrays, next to a 'ref' to
//    another element of the same array.
//  - k: a by-value record that is one field of a record, next to a 'ref' to
//    another field of the same record.

interface { function main(); }

import Test;

type R = {a: i32[3], n: i32};
type P = {x: i32, y: i32};
type S = {p: P, n: i32};

function f(ref n: i32, b: i32[]): i32
    requires sizeof(b) == u64(3);
    ensures return == b[0];
{
    n = 5;
    return b[0];
}

function g(ref x: i32, ref y: i32)
{
    x = 7;
    y = 8;
}

function h(ref x: i32[3], b: i32[]): i32
    requires sizeof(b) == u64(3);
    ensures return == b[2];
{
    x[2] = 9;
    return b[2];
}

function k(ref n: i32, b: P): i32
    ensures return == b.x;
{
    n = 5;
    return b.x;
}

function main()
{
    var r: R = {a = [1, 2, 3], n = 0};

    var v1 = f(r.n, r.a);
    assert v1 == 1;
    print_i32(v1);
    print_i32(r.n);

    g(r.n, r.a[1]);
    print_i32(r.n);
    print_i32(r.a[1]);

    var m = [[1, 2, 3], [4, 5, 6]];
    var v2 = h(m[0], m[1]);
    assert v2 == 6;
    print_i32(v2);
    print_i32(m[0][2]);

    var s: S = {p = {x = 3, y = 4}, n = 0};
    var v3 = k(s.n, s.p);
    assert v3 == 3;
    print_i32(v3);
    print_i32(s.n);
}
