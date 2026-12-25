// Loop invariants that don't hold.

use diva_contracts::{invariant, requires};

// `i` reaches `s.len()`: the invariant reads past the end
#[requires(s.len() > 0)]
fn last(s: &[i32]) -> i32 {
    let mut i = 0;
    while i < s.len() {
        invariant!(i <= s.len() && s[i] >= -1000000);
        i += 1;
    }
    0
}

// the loop writes `s[0]`: the invariant on it doesn't hold
#[requires(s.len() > 0 && s[0] == 3)]
fn clear(s: &mut [i32]) {
    let mut i = 0;
    while i < s.len() {
        invariant!(i <= s.len() && s[0] == 3);
        s[i] = 0;
        i += 1;
    }
}

fn main() {
    let mut a = [3];
    clear(&mut a);
    let _ = last(&a);
    std::process::exit(0);
}
