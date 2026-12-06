// Contracts are attributes of the crate `diva-contracts`. `prove` proves that each
// function meets its contract, and that `main` doesn't fail, with the overflow checks
// of the `i32`s: the contracts must be strong enough.

use diva_contracts::{ensures, requires};

#[requires(0 <= x && x <= 1000)]
#[ensures(|r| r == 2 * x)]
fn twice(x: i32) -> i32 {
    x * 2
}

#[requires(0 <= a && a <= 100)]
#[requires(0 <= b && b <= 100)]
#[ensures(|r| r >= a && r >= b)]
#[ensures(|m| m <= 100)]
fn max(a: i32, b: i32) -> i32 {
    if a > b {
        return a;
    }
    b
}

fn main() {
    std::process::exit(twice(3) + max(1, 2));
}
