// Contracts that functions writing through `&mut` don't meet.

use diva_contracts::{ensures, requires};

// a wrong `old`: `s[i]` is the old `s[j]`, not the old `s[i]`
#[requires(i < s.len() && j < s.len())]
#[ensures(|_| s[i] == old(s[i]))]
fn swap(s: &mut [i32], i: usize, j: usize) {
    let t = s[i];
    s[i] = s[j];
    s[j] = t;
}

// an `ensures` on an element that the function changes
#[requires(s.len() > 1 && s[1] == 5)]
#[ensures(|_| s[1] == 5)]
fn bump(s: &mut [i32]) {
    s[1] = 6;
}

fn main() {
    let mut a = [1, 5];
    swap(&mut a, 0, 1);
    a[1] = 5;
    bump(&mut a);
}
