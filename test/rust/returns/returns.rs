// `return` in the middle of a function, and recursion.

fn fact(n: u64) -> u64 {
    if n == 0 {
        return 1;
    }
    n * fact(n - 1)
}

fn first_divisor(n: i32, d: i32) -> i32 {
    if d * d > n {
        return n;
    } else if n % d == 0 {
        return d;
    }
    let next = d + 1;
    first_divisor(n, next)
}

fn main() {
    let x = 1;
    {
        let x = 2;
        if x > 5 {
            return;
        }
    }
    // `x` is the first one here: 1
    if fact(5) != 120 {
        std::process::exit(1);
    }
    std::process::exit(first_divisor(91, 2) + x);
}
