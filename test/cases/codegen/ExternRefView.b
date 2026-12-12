module ExternRefView

// An extern function with a 'ref' parameter of incomplete array type
// (fill_bytes of Test.b, which sets bytes[i] to i + 1). The C function
// is given a descriptor, and the elements that the descriptor points to
// are often part of a larger object: one field of a record, or one row
// of an array of arrays. Everything else in that object must survive
// the call.

interface {
    function main();
}

import Test;

type R = {before: i32, buf: u8[4], after: i32};

// Passes its own 'ref' parameter on to the extern function.
function forward(ref bytes: u8[])
{
    fill_bytes(bytes);
}

// 'row' is passed by value, so it is a read-only view of the caller's
// array for the whole of this function, including the call that fills
// 'other'.
function fill_beside(row: u8[], ref other: u8[])
    requires sizeof(row) == 3;
    requires sizeof(other) == 3;
{
    fill_bytes(other);
    print_u8(row[0]);
    print_u8(row[2]);
    print_u8(other[0]);
    print_u8(other[2]);
}

// A reference to one row is live across a call that fills the other.
function ref_beside()
{
    var m: u8[2][3];
    m[0][1] = 50;
    ref row = m[0];
    fill_bytes(m[1]);
    print_u8(row[1]);
    print_u8(m[1][1]);
    fill_bytes(row);
    print_u8(m[0][1]);
}

// One row of an allocatable array of rows: the elements are in the
// middle of a heap block.
function heap_row()
{
    var h: u8[*][3];
    alloc_array<u8[3]>(h, 3);
    h[0][2] = 60;
    h[2][0] = 70;
    fill_bytes(h[1]);
    print_u8(h[0][2]);
    print_u8(h[1][0]);
    print_u8(h[1][2]);
    print_u8(h[2][0]);
    free_array<u8[3]>(h);
}

function main()
{
    // One field of a record: the fields on either side must survive.
    var r: R;
    r.before = 7;
    r.after = 9;
    fill_bytes(r.buf);
    print_i32(r.before);
    print_u8(r.buf[0]);
    print_u8(r.buf[3]);
    print_i32(r.after);

    // A whole fixed-size array.
    var a: u8[3];
    fill_bytes(a);
    print_u8(a[2]);

    // One row of an array of arrays (2 rows of 3): the other row
    // must survive.
    var m: u8[2][3];
    fill_bytes(m[1]);
    print_u8(m[0][0]);
    print_u8(m[1][0]);
    print_u8(m[1][2]);

    // An allocatable array, empty and then allocated.
    var v: u8[*];
    fill_bytes(v);
    alloc_array<u8>(v, 5);
    fill_bytes(v);
    print_u8(v[4]);

    // Through a 'ref' parameter of a Babylon function.
    var s: R;
    forward(s.buf);
    print_i32(s.before);
    print_u8(s.buf[3]);
    print_i32(s.after);

    free_array<u8>(v);

    // A by-value view of one row, while the other row is filled.
    var n: u8[2][3];
    n[0][0] = 40;
    n[0][2] = 42;
    fill_beside(n[0], n[1]);

    ref_beside();
    heap_row();
}
