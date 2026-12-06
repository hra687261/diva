pub mod shapes;

use diva_contracts::*;

#[requires(0 <= x && x <= 1000)]
#[ensures(|r| r == 2 * x)]
pub fn doubled(x: i32) -> i32 {
    x * 2
}
