// Contracts on elements that Lean must reject.

use diva_contracts::{ensures, requires};

// `a[4]` is out of bounds, even if the clause holds for any value of `a[4]`
#[ensures(|r| r == a[4] - a[4])]
fn past(a: &[i32; 4]) -> i32 {
    0
}

// the `requires` misses `i < s.len()`, so `s[i]` may panic
#[requires(i <= s.len())]
fn get(s: &[i32], i: usize) -> i32 {
    s[i]
}

// the wrong index
#[requires(s.len() > 1)]
#[ensures(|r| r == s[1])]
fn first(s: &[i32]) -> i32 {
    s[0]
}

// a caller must show that the index of the `requires` is in bounds
#[requires(s[i] > 0)]
fn positive(s: &[i32], i: usize) -> i32 {
    s[i]
}

fn main() {
    let a = [1, 2, 3, 4];
    std::process::exit(positive(&a, 4));
}
