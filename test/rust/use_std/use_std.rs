// Only the modules of the crate and `diva_contracts` may be imported: `std` isn't read.

use std::cmp::max;

fn main() {
    std::process::exit(max(1, 2));
}
