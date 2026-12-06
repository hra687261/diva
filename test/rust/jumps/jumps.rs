// `return`, `break` and `continue` in the middle of the code. `return` ends the function,
// `break` calls the code after the loop, and `continue` starts the next iteration (with
// the next value of the range, in a `for`).

fn smallest_divisor(n: i32) -> i32 {
    for d in 2..n {
        if n % d == 0 {
            return d;
        }
    }
    n
}

fn main() {
    let mut odd = 0;
    for i in 0..10 {
        if i % 2 == 0 {
            continue;
        }
        odd += i;
    }
    let mut k = 0;
    loop {
        k += 1;
        if k * k > 50 {
            break;
        }
    }
    let mut j = 0;
    while j < 100 {
        j += 1;
        if j < 3 {
            continue;
        }
        break;
    }
    std::process::exit(odd * 10000 + k * 100 + j + smallest_divisor(91));
}
