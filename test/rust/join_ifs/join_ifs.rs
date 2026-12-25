// Each `if` writes locals, so the code after it is a join point, inside the join point of
// the `if` before. The analysis runs the body of each one once per precondition.

fn idx(i: i32) -> i32 {
    i
}

fn main() {
    let mut e = idx(8);
    let mut t = 0;
    if e > 0 {
        t += e;
        e -= 1;
    }
    if e > 0 {
        t += e;
        e -= 1;
    }
    if e > 0 {
        t += e;
        e -= 1;
    }
    if e > 0 {
        t += e;
        e -= 1;
    }
    if e > 0 {
        t += e;
        e -= 1;
    }
    if e > 0 {
        t += e;
        e -= 1;
    }
    let mut s = 0;
    for x in 0..e {
        s += x;
    }
    std::process::exit(s + t);
}
