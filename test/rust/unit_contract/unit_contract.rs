// A function that gives `()` may have a contract: `requires`, and `ensures(|_| ...)`.
// `prove` proves that `check_range` can't overflow when `a` is in [0, 100].

use diva_contracts::{ensures, requires};

#[requires(0 <= a && a <= 100)]
#[ensures(|_| true)]
fn check_range(a: i32) {
    let b = a * 1000;
    assert!(b <= 100000);
}

fn main() {
    check_range(3);
}
