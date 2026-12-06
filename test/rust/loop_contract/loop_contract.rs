// A loop without `invariant!`: `prove` uses the invariant `true`, which is too weak here:
// `s += i` may overflow. When Lean rejects the proof, `prove` says which function has such
// a loop.

use diva_contracts::{ensures, requires};

#[requires(0 <= n && n <= 100)]
#[ensures(|r| r >= 0)]
fn sum(n: i32) -> i32 {
    let mut s = 0;
    for i in 0..n {
        s += i;
    }
    s
}

fn main() {
    std::process::exit(sum(10));
}
