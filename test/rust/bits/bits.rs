// `&`, `|`, `^` and shifts by a variable. With the `requires` of `f`, the analysis proves
// each `assert!` from the interval of the operation. A shift by at least the width of the
// type panics: `analyze --entry shift` reports that `k` may be 32.
use diva_contracts::requires;

#[requires(0 <= x && x <= 1000 && 0 <= k && k <= 3)]
fn f(x: i32, k: u32) -> i32 {
    let a = x & 255;
    let b = x >> k;
    let c = x << k;
    let d = x | 7;
    let e = x ^ k as i32;
    let g = (x - 2000) & (k as i32 - 8);
    assert!(0 <= a && a <= 255);
    assert!(0 <= b && b <= 1000);
    assert!(0 <= c && c <= 8000);
    assert!(7 <= d && d <= 1023);
    assert!(0 <= e && e <= 1023);
    assert!(-2048 <= g && g <= 2047);
    a + b + c + d + e + g
}

#[requires(k <= 32)]
fn shift(k: u32) -> u32 {
    1 << k
}

// A rotation: the bits shifted out of `u << k` are lost, as in Rust.
fn rotate(u: u32, k: u32) -> u32 {
    (u << k) | (u >> (32 - k))
}

fn main() {
    let mut r = rotate(0x8000_0001, 4);
    r ^= 3;
    r <<= 1;
    std::process::exit(f(1000, 3) + shift(4) as i32 + (r & 255) as i32 - 9000);
}
