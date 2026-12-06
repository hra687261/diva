// Loops with `invariant!(e);` at the start of their body. The invariant holds each time
// the loop tests its condition. `prove` proves each loop as a function whose contract is:
// the invariant, and the `requires` of the function about the locals that the loop doesn't
// change, give the `ensures` of the function.

use diva_contracts::{ensures, invariant, requires};

#[requires(0 <= n && n <= 1000)]
#[ensures(|r| r == n)]
fn count(n: i32) -> i32 {
    let mut i = 0;
    while i < n {
        invariant!(0 <= i && i <= n);
        i += 1;
    }
    i
}

// two locals change in the loop: `i` and `s`. In a `for`, `i` may be `n` when the loop
// tests its condition for the last time.
#[requires(0 <= n && n <= 1000)]
#[ensures(|r| r == 2 * n)]
fn twice(n: i32) -> i32 {
    let mut s = 0;
    for i in 0..n {
        invariant!(0 <= i && i <= n);
        invariant!(s == 2 * i);
        s += 2;
    }
    s
}

// the loop changes `n`: the `requires` about `n` don't hold in the loop, so the invariant
// bounds `n` again
#[requires(0 <= n && n <= 1000)]
#[ensures(|r| r == 0)]
fn down(mut n: i32) -> i32 {
    while n > 0 {
        invariant!(0 <= n && n <= 1000);
        n -= 1;
    }
    n
}

// nested loops: the inner invariant repeats what the inner loop needs from the outer one
#[requires(0 <= n && n <= 100)]
#[ensures(|r| r == 10 * n)]
fn tens(n: i32) -> i32 {
    let mut s = 0;
    for i in 0..n {
        invariant!(0 <= i && i <= n && s == 10 * i);
        for j in 0..10 {
            invariant!(0 <= j && j <= 10 && 0 <= i && i < n && s == 10 * i + j);
            s += 1;
        }
    }
    s
}

// no contract: `prove` gives `steps` the empty contract, and proves that its invariant
// holds and that `steps` doesn't fail
fn steps(n: i32) -> i32 {
    let mut i = 0;
    while i < n && i < 100 {
        invariant!(0 <= i && i <= 100);
        i += 1;
    }
    i
}

// a loop in `main`: `prove` proves its invariant in the proof of the program. `steps` has
// no contract, so nothing is known of its result: adding it to the sum may overflow.
fn main() {
    steps(7);
    let mut s = 0;
    for k in 0..5 {
        invariant!(0 <= k && k <= 5 && s == 3 * k);
        s += 3;
    }
    std::process::exit(count(3) + twice(4) + down(5) + tens(2) + s);
}
