// `a.len()` and `a.is_empty()` in contracts, on arrays, slices and `Vec`s.

use diva_contracts::{ensures, requires};

#[ensures(|r| r == s.len())]
fn size(s: &[i32]) -> usize {
    s.len()
}

#[requires(!s.is_empty())]
#[ensures(|r| r < s.len())]
fn last_index(s: &[i32]) -> usize {
    s.len() - 1
}

#[requires(v.len() < 100)]
#[ensures(|r| r == v.len() + 1)]
fn one_more(v: &Vec<i32>) -> usize {
    v.len() + 1
}

#[requires(i < a.len())]
#[ensures(|r| r == a.len() - i)]
fn rest(a: &[i32; 4], i: usize) -> usize {
    4 - i
}

fn main() {
    let a = [1, 2, 3, 4];
    let v = vec![5, 6];
    let n = size(&a) + last_index(&a[1..]) + one_more(&v) + rest(&a, 1);
    std::process::exit(n as i32);
}
