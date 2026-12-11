// `prove` on code that builds structs and reads their fields. A struct is the constructor
// `%n` applied to the list of its fields, and `wp` follows them.

use diva_contracts::{ensures, requires};

struct Point {
    x: i32,
    y: i32,
}

#[requires(a > 0 && a < 100)]
#[ensures(|r| r == 2 * a + 2)]
fn sum(a: i32) -> i32 {
    let p = Point { x: a, y: 2 };
    p.x + p.x + p.y
}

#[requires(a > 0 && a < 100)]
#[ensures(|r| r == a + 1)]
fn bump(a: i32) -> i32 {
    let mut q = Point { x: a, y: 1 };
    q.x += 1;
    q.x
}

fn main() {
    std::process::exit(sum(10) + bump(1));
}
