// Contracts on unsigned integers. The type of a parameter and of the result adds its
// range to the contract: `x` is in [0, 4294967295]. `dec(0)` overflows.

use diva_contracts::{ensures, requires};

#[ensures(|r| r < 10)]
fn digit(x: u32) -> u32 {
    x % 10
}

#[requires(x > 0)]
#[ensures(|r| r == x - 1)]
fn dec(x: u32) -> u32 {
    x - 1
}

fn main() {
    if digit(dec(0)) == 9 {
        std::process::exit(9);
    }
}
