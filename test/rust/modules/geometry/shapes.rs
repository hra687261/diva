use crate::util::clamp;
use diva_contracts::{ensures, requires};

#[ensures(|r| 0 <= r && r <= 1000)]
pub fn side(x: i32) -> i32 {
    clamp(x, 0, 1000)
}

// `super` is the module `geometry`
#[requires(0 <= w && w <= 100 && 0 <= h && h <= 100)]
#[ensures(|r| r == 2 * (w + h))]
pub fn perimeter(w: i32, h: i32) -> i32 {
    super::doubled(w + h)
}
