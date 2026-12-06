// The invariant is too weak: it says nothing of `s`. So Lean can't prove that `s + 2`
// doesn't overflow, nor that `s == 2 * n` when the loop ends.

use diva_contracts::{ensures, invariant, requires};

#[requires(0 <= n && n <= 1000)]
#[ensures(|r| r == 2 * n)]
fn twice(n: i32) -> i32 {
    let mut s = 0;
    for i in 0..n {
        invariant!(0 <= i && i <= n);
        s = s + 2;
    }
    s
}

fn main() {
    std::process::exit(twice(5));
}
