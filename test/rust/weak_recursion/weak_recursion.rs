// The contract of `sum` is too weak: `n + sum(n - 1)` may overflow, since `ensures` doesn't
// bound the result. `prove` fails.

use diva_contracts::{ensures, requires};

#[requires(0 <= n && n <= 100)]
#[ensures(|r| r >= 0)]
fn sum(n: i32) -> i32 {
    if n == 0 {
        return 0;
    }
    n + sum(n - 1)
}

fn main() {
    std::process::exit(sum(10));
}
