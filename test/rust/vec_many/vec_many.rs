// Many `Vec` operations in one function, with join points nested in each other.

struct Stack {
    items: Vec<i32>,
}

impl Stack {
    fn add(&mut self, x: i32) {
        self.items.push(x);
    }
}

struct Pair {
    a: [i32; 2],
    v: Vec<i32>,
}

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
    let mut st = Stack { items: Vec::new() };
    st.add(1);
    st.add(2);
    st.add(3);
    let p = Pair { a: [1, 2], v: vec![3, 4] };
    let mut q = p;
    q.a[0] = 9;
    q.v[0] = 9;
    let mut v = vec![1, 2];
    let mut w = v.clone();
    v.push(3);
    w[0] = 5;
    w.push(6);
    v[1] = 7;
    let mut r = vec![vec![0; 2]; 3];
    r[0][1] = 4;
    let mut m: Vec<Vec<i32>> = Vec::with_capacity(2);
    m.push(vec![1]);
    m.push(vec![2, 3]);
    m[1][0] = 6;
    let mut s = vec![5, 6, 7];
    zero(&mut s);
    let sl = &mut s;
    sl[1] = 1;
    s.push(8);
    let mut c = vec![1, 2, 3];
    c.swap(0, 2);
    c.clear();
    let mut a = [4, 5, 6];
    a.swap(0, 1);
    let mut f = vec![0; 3];
    f.push(f.len());
    let mut sum = 0;
    for x in v.iter() {
        sum += x;
    }
    for x in w.clone() {
        sum += x;
    }
    let checks = [
        st.items.len() == 3 && st.items[2] == 3,
        q.a[0] == 9 && q.v[0] == 9 && q.v[1] == 4,
        v.len() == 3 && v[0] == 1 && v[1] == 7 && v[2] == 3,
        w.len() == 3 && w[0] == 5 && w[1] == 2 && w[2] == 6,
        r[0][1] == 4 && r[1][1] == 0 && r[2][1] == 0 && r[1].len() == 2 && r[0].len() == 2,
        m[1][0] == 6 && m[0][0] == 1 && m.len() == 2,
        s[0] == 0 && s[1] == 1 && s[3] == 8 && total(&s[1..]) == 16,
        c.is_empty() && a[0] == 5 && a[1] == 4,
        f.len() == 4 && f[3] == 3,
        sum == 11 + 13,
    ];
    let mut code: usize = 0;
    for k in 0..checks.len() {
        if !checks[k] {
            code = k + 1;
        }
    }
    std::process::exit(code as i32);
}
