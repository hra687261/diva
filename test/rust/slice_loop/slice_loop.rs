// Loops that read and write the slices of their function.

use diva_contracts::{ensures, invariant, requires};

// the sum of at most 100 `i16`s fits in an `i32`
#[requires(s.len() <= 100)]
fn sum(s: &[i16]) -> i32 {
    let mut t: i32 = 0;
    let mut i = 0;
    while i < s.len() {
        invariant!(i <= s.len() && t >= -32768 * i && t <= 32767 * i);
        t += s[i] as i32;
        i += 1;
    }
    t
}

// the index of the first `x`, or `s.len()`
#[ensures(|r| r <= s.len())]
#[ensures(|r| r == s.len() || s[r] == x)]
fn find(s: &[i32], x: i32) -> usize {
    let mut i = 0;
    while i < s.len() {
        invariant!(i <= s.len());
        if s[i] == x {
            return i;
        }
        i += 1;
    }
    s.len()
}

// fills `s` with `x`: its length doesn't change
#[requires(s.len() > 0)]
#[ensures(|_| s.len() == old(s.len()))]
fn fill(s: &mut [i32], x: i32) {
    let mut i = 0;
    while i < s.len() {
        invariant!(i <= s.len());
        s[i] = x;
        i += 1;
    }
}

// writes `s` from index 1 on: `s[0]` stays
#[requires(s.len() > 0 && s[0] == 3)]
#[ensures(|_| s[0] == 3)]
fn zero_tail(s: &mut [i32]) {
    let mut i = 1;
    while i < s.len() {
        invariant!(1 <= i && i <= s.len());
        invariant!(s[0] == 3);
        s[i] = 0;
        i += 1;
    }
}

fn main() {
    let mut a = [3, 9, 4];
    let _ = sum(&[1, 2, 3]);
    let k = find(&a, 9);
    zero_tail(&mut a);
    let z = a[0];
    // `fill` writes the array of `a`: only its length is known after
    fill(&mut a[1..], 7);
    std::process::exit(z - 3 + k as i32 - 1);
}
