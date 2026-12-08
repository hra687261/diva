// `panic!`, `assert!` and `unreachable!` are runtime errors. `analyze` finds where they may
// fail: here `div` may divide by zero, and `digit` may panic.

fn div(a: i32, b: i32) -> i32 {
    a / b
}

fn digit(n: u8) -> u8 {
    assert!(n < 100, "n has two digits at most");
    if n < 10 {
        n
    } else if n < 100 {
        n / 10
    } else {
        unreachable!()
    }
}

fn sign(x: i8) -> i8 {
    if x > 0 {
        1
    } else if x < 0 {
        -1
    } else if x == 0 {
        0
    } else {
        panic!("not a number")
    }
}

fn main() {
    let d = digit(42);
    assert!(d == 4);
    if sign(-5) != -1 {
        std::process::exit(1);
    }
    std::process::exit(div(1, 0));
}
