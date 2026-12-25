// `pop` gives `None` on an empty `Vec`. `push` can read the `Vec`. `swap`, `clear`.

fn main() {
    let mut e: Vec<i32> = Vec::new();
    let none = e.pop().is_none();
    e.push(e.len() as i32);
    e.push(e.len() as i32);
    let last = e.pop();
    let mut c = vec![1, 2, 3];
    c.swap(0, 2);
    let c0 = c[0];
    c.clear();
    let mut a = [4, 5, 6];
    a.swap(0, 1);
    let mut f = vec![0; 3];
    f.push(f.len());
    let checks = [
        none && e.len() == 1 && e[0] == 0,
        match last { Some(x) => x == 1, None => false },
        c.is_empty() && c0 == 3 && a[0] == 5 && a[1] == 4,
        f.len() == 4 && f[3] == 3,
    ];
    let mut code: usize = 0;
    for k in 0..checks.len() {
        if !checks[k] {
            code = k + 1;
        }
    }
    std::process::exit(code as i32);
}
