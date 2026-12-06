use diva_contracts::{ensures, requires};

#[requires(lo <= hi)]
#[ensures(|r| lo <= r && r <= hi)]
pub fn clamp(x: i32, lo: i32, hi: i32) -> i32 {
    if x < lo {
        lo
    } else if x > hi {
        hi
    } else {
        x
    }
}

pub mod inner {
    use diva_contracts::{ensures, requires};

    #[requires(0 <= x && x <= 1000)]
    #[ensures(|r| r == 2 * x)]
    pub fn twice(x: i32) -> i32 {
        self::helper(x) * 2
    }

    #[ensures(|r| r == x)]
    fn helper(x: i32) -> i32 {
        x
    }
}

// skipped, as `rustc` without `--test` does
#[cfg(test)]
mod tests {
    #[test]
    fn clamps() {
        assert!(super::clamp(5, 0, 3) == 3);
    }
}
