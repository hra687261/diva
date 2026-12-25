// `&v` and `&mut v` on a `Vec` are slices of its elements. Writes through them stay, and a
// `push` after them keeps them.

fn total(s: &[i32]) -> i32 {
    let mut t = 0;
    for x in s {
        t += x;
    }
    t
}

fn zero(s: &mut [i32]) {
    s[0] = 0;
}

fn main() {
    let mut s = vec![5, 6, 7];
    zero(&mut s);
    let sl = &mut s;
    sl[1] = 1;
    s.push(8);
    let mut sum = 0;
    for x in s.iter() {
        sum += x;
    }
    for x in s.clone() {
        sum += x;
    }
    let checks = [
        s[0] == 0 && s[1] == 1 && s[3] == 8,
        total(&s) == 16 && total(&s[1..]) == 16,
        sum == 32,
    ];
    let mut code: usize = 0;
    for k in 0..checks.len() {
        if !checks[k] {
            code = k + 1;
        }
    }
    std::process::exit(code as i32);
}
