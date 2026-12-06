// A loop without `invariant!` gets the invariant `true`, with the types of the locals:
// `x` is an `i32`. That is enough when the proof needs nothing else from the iterations
// before.

use diva_contracts::ensures;

// `x / 2` can't overflow. When the loop ends, the condition is false, so `x <= 0`.
#[ensures(|r| r <= 0)]
fn halve(mut x: i32) -> i32 {
    while x > 0 {
        x = x / 2;
    }
    x
}

// the condition bounds `x`, so `x * 2` can't overflow
#[ensures(|r| r <= 0 || r >= 1000)]
fn grow(mut x: i32) -> i32 {
    while x > 0 && x < 1000 {
        x = x * 2;
    }
    x
}

fn main() {
    halve(37);
    std::process::exit(grow(3));
}
