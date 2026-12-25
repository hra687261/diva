// Contracts of functions that write through `&mut` slices and arrays.

use diva_contracts::{ensures, requires};

#[requires(i < s.len())]
#[ensures(|_| s[i] == x)]
fn set(s: &mut [i32], i: usize, x: i32) {
    s[i] = x;
}

#[requires(i < s.len() && j < s.len())]
#[ensures(|_| s[i] == old(s[j]) && s[j] == old(s[i]))]
fn swap(s: &mut [i32], i: usize, j: usize) {
    let t = s[i];
    s[i] = s[j];
    s[j] = t;
}

#[ensures(|_| a[1] == 0)]
fn clear1(a: &mut [i32; 3]) {
    a[1] = 0;
}

// `d` and `s` don't overlap: Rust's borrows ensure it, and `prove` checks it at each call
#[requires(d.len() > 0 && s.len() > 0)]
#[ensures(|_| d[0] == 9 && s[0] == old(s[0]))]
fn mark(d: &mut [i32], s: &[i32]) {
    d[0] = 9;
}

fn main() {
    let mut a = [1, 2, 3];
    let b = [4, 5];
    set(&mut a, 0, 7);
    swap(&mut a, 0, 2);
    let x = a[2];
    mark(&mut a, &b);
    clear1(&mut a);
    // `b` is not written. After `clear1`, only `a[1]` is known.
    std::process::exit(x - 7 + a[1] + b[1] - 5);
}
