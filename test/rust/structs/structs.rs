// Structs with named fields: a struct is the tuple of its fields, in the order of the
// struct, as an OCaml record. A field of a `mut` local may be assigned: the local gets a
// new struct.

#[derive(Clone, Copy)]
struct Point {
    x: i32,
    y: i32,
}

struct Segment {
    from: Point,
    to: Point,
}

// a struct as a parameter and as a result
fn shift(p: Point, d: i32) -> Point {
    Point { y: p.y + d, x: p.x + d }
}

fn length(s: Segment) -> i32 {
    (s.to.x - s.from.x) + (s.to.y - s.from.y)
}

fn main() {
    let p = Point { x: 1, y: 2 };
    // `..p`: the fields that aren't given are those of `p`
    let q = Point { x: 5, ..p };
    let mut s = Segment { from: p, to: shift(q, 1) };
    // fields of fields
    s.to.y = 10;
    s.from.x += 1;
    // `q.y` is 2: the division can't fail
    std::process::exit(length(s) + 100 / q.y);
}
