// Contracts and loop invariants that read the fields of structs (`p.x`, `s.from.y`).
// `main` doesn't call `twice`: with the three calls, the proof of `main` takes too long.

use diva_contracts::{ensures, invariant, requires};

struct Point {
    x: i32,
    y: i32,
}

struct Segment {
    from: Point,
    to: Point,
}

#[requires(0 <= p.x && p.x <= 100 && 0 <= p.y && p.y <= 100)]
#[ensures(|r| r.x == p.y && r.y == p.x)]
fn swap(p: Point) -> Point {
    Point { x: p.y, y: p.x }
}

#[requires(0 <= s.from.y && s.from.y <= s.to.y && s.to.y <= 100)]
#[ensures(|r| r == s.to.y - s.from.y)]
fn height(s: Segment) -> i32 {
    s.to.y - s.from.y
}

#[requires(0 <= n && n <= 1000)]
#[ensures(|r| r == 2 * n)]
fn twice(n: i32) -> i32 {
    let mut c = Point { x: 0, y: 0 };
    while c.x < n {
        invariant!(0 <= c.x && c.x <= n && c.y == 2 * c.x);
        c.y += 2;
        c.x += 1;
    }
    c.y
}

fn main() {
    let q = swap(Point { x: 1, y: 2 });
    let s = Segment { from: Point { x: 0, y: 1 }, to: Point { x: 0, y: 4 } };
    std::process::exit(q.x * 10 + q.y + height(s));
}
