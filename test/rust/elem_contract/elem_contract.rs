// Contracts that read the elements of slices, arrays and `Vec`s (`s[i]`).

use diva_contracts::{ensures, requires};

#[requires(s.len() > 0)]
#[ensures(|r| r == s[0])]
fn first(s: &[i32]) -> i32 {
    s[0]
}

#[requires(!s.is_empty())]
#[ensures(|r| r == s[s.len() - 1])]
fn last(s: &[i32]) -> i32 {
    s[s.len() - 1]
}

#[requires(i < s.len())]
#[ensures(|r| r == s[i])]
fn get(s: &[i8], i: usize) -> i8 {
    s[i]
}

// a read of a sub-slice
#[requires(s.len() >= 3)]
#[ensures(|r| r == s[1] + s[2])]
fn middle(s: &[i16]) -> i32 {
    let t = &s[1..3];
    t[0] as i32 + t[1] as i32
}

#[requires(i < 4 && a[i] < 100)]
#[ensures(|r| r == a[i] + 1)]
fn next(a: &[i32; 4], i: usize) -> i32 {
    a[i] + 1
}

#[requires(v.len() > 1)]
#[ensures(|r| r == v[1])]
fn second(v: Vec<u8>) -> u8 {
    v[1]
}

fn main() {
    let a = [1, 2, 3, 4];
    std::process::exit(next(&a, 2));
}
