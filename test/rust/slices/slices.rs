// Slices `&[T]` and `&mut [T]`: they share the array they come from, with no copy.

fn sum(s: &[i32]) -> i32 {
    let mut t = 0;
    for x in s {
        t += x;
    }
    t
}

fn count(s: &[i32]) -> usize {
    let mut n = 0;
    for _ in s.iter() {
        n += 1;
    }
    n
}

// the caller sees the writes
fn fill(s: &mut [i32], v: i32) {
    for i in 0..s.len() {
        s[i] = v;
    }
}

fn bump(a: &mut [i32; 3]) {
    a[0] += 1;
}

fn first_row(m: &mut [[i32; 2]]) {
    m[0][1] = 5;
}

fn main() {
    let mut a = [1, 2, 3, 4, 5];
    let total = sum(&a);
    let mid = &a[1..4];
    let inner = &mid[1..];
    let (m2, i0) = (mid[2], inner[0]);
    let n = count(&a[..2]) + count(&a[3..]) + inner.len() + a[..=1].len();
    fill(&mut a[3..], 0);
    let s: &[i32] = &a;
    let e = s[4];
    let mut b = [7, 8, 9];
    bump(&mut b);
    let r = &mut b;
    r[2] = 1;
    let mut m = [[0; 2]; 3];
    first_row(&mut m);
    let mut c = 0;
    for x in a.iter() {
        c += x;
    }
    let checks = [
        total == 15,
        m2 == 4 && i0 == 3,
        n == 2 + 2 + 2 + 2,
        a[3] == 0 && a[4] == 0 && e == 0,
        b[0] == 8 && b[2] == 1,
        m[0][1] == 5,
        c == 6 && !s.is_empty() && a[..0].is_empty(),
    ];
    let mut code: usize = 0;
    for k in 0..checks.len() {
        if !checks[k] {
            code = k + 1;
        }
    }
    std::process::exit(code as i32);
}
