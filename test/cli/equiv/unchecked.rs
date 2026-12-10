// `clamp` of `clamp.rs` without its `requires`: when `hi < x < lo`, it gives `hi`, and
// `clamp` of `equiv.ml` gives `lo`.

fn clamp(x: i32, lo: i32, hi: i32) -> i32 {
    if x > hi { hi } else if x < lo { lo } else { x }
}

fn main() {}
