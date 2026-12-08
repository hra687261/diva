// Loops: a loop is a recursive function of the locals that it assigns. Each iteration
// calls it again with their values, and the loop ends by calling the code after it.
// `analyze` reports the overflow of the sums: the intervals of a loop are widened, and
// nothing bounds a sum. Relations between the locals, such as `s <= i * i * i`, would be
// needed.

fn sum(n: i32) -> i32 {
    let mut s = 0;
    for i in 1..=n {
        s += i;
    }
    s
}

fn digits(mut n: i32) -> i32 {
    let mut d = 1;
    while n >= 10 {
        n = n / 10;
        d += 1;
    }
    d
}

fn main() {
    let mut s = 0;
    let mut i = 0;
    loop {
        s += i * i;
        i += 1;
        if i >= 5 {
            break;
        }
    }
    let mut t = 0;
    for k in 0..10 {
        t += k;
    }
    let mut n = 12345;
    let mut d = 1;
    while n >= 10 {
        n = n / 10;
        d += 1;
    }
    std::process::exit(s * 10000 + t * 10 + d + sum(3) + digits(7));
}
