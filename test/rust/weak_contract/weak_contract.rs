// A contract that is too weak: `ensures` bounds the result only from below, so `prove`
// can't prove that `twice(3) + twice(4)` doesn't overflow in `main`.

use diva_contracts::{ensures, requires};

#[requires(0 <= x && x <= 1000)]
#[ensures(|r| r >= x)]
fn twice(x: i32) -> i32 {
    x * 2
}

fn main() {
    std::process::exit(twice(3) + twice(4));
}
