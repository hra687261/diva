// `Vec`: a move shares the elements, `clone` copies them, and `push` grows the array.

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

fn twice(mut v: Vec<i32>) -> Vec<i32> {
    let n = v.len();
    for i in 0..n {
        let x = v[i];
        v.push(x);
    }
    v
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
    let mut d = twice(vec![1, 2, 3]);
    d = twice(d);
    let mut m: Vec<Vec<i32>> = Vec::with_capacity(2);
    m.push(vec![1]);
    m.push(vec![2, 3]);
    m[1][0] = 6;
    let checks = [
        st.items.len() == 3 && st.items[2] == 3,
        q.a[0] == 9 && q.v[0] == 9 && q.v[1] == 4,
        v.len() == 3 && v[0] == 1 && v[1] == 7 && v[2] == 3,
        w.len() == 3 && w[0] == 5 && w[1] == 2 && w[2] == 6,
        r[0][1] == 4 && r[1][1] == 0 && r[2][1] == 0 && r[0].len() == 2,
        d.len() == 12 && d[11] == 3,
        m[1][0] == 6 && m[0][0] == 1 && m.len() == 2,
    ];
    let mut code: usize = 0;
    for k in 0..checks.len() {
        if !checks[k] {
            code = k + 1;
        }
    }
    std::process::exit(code as i32);
}
