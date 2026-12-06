// A crate with 3 modules: `geometry` (in `geometry.rs`), `geometry::shapes` (in
// `geometry/shapes.rs`) and `util` (in `util/mod.rs`), which has the module `inner` in it.
// `diva rust CMD Cargo.toml` reads them all, and so does `diva rust CMD modules.rs`: the
// files come from the `mod` items. A function is named by its path, such as
// `util::inner::helper`, so it may have the name of a function of another module. Each
// module imports the contracts that it uses.

mod geometry;
mod util;

use diva_contracts::{ensures, requires};
use geometry::shapes::{perimeter as perim, side};
use util::*;

#[requires(x <= 100)]
#[ensures(|r| r == x + 1)]
fn helper(x: i32) -> i32 {
    x + 1
}

fn main() {
    let a = side(12);
    let p = perim(3, 4);
    let s = geometry::doubled(a);
    std::process::exit(clamp(a + p + s, 0, 100) + inner::twice(helper(1)));
}
