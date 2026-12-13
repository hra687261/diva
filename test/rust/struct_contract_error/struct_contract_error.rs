// A contract that reads a field that the struct doesn't have.

use diva_contracts::ensures;

struct Point {
    x: i32,
    y: i32,
}

#[ensures(|r| r == p.z)]
fn get(p: Point) -> i32 {
    p.x
}

fn main() {
    std::process::exit(get(Point { x: 1, y: 2 }));
}
