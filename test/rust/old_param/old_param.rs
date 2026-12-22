// `old(e)` in an `ensures`: the value of `e` before the call. A parameter keeps its value.

use diva_contracts::{ensures, requires};

#[requires(0 <= x && x <= 1000)]
#[ensures(|r| r == old(x) + 1)]
fn next(x: i32) -> i32 {
    x + 1
}

fn main() {
    std::process::exit(next(3));
}
