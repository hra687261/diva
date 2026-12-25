// Arrays `[T; N]`: literals, `[v; N]`, indexing, writes, `len`, `for`, and copies. An array
// is a value: a copy doesn't share the elements.

struct Grid {
    cells: [[i32; 3]; 2],
    size: usize,
}

enum Shape {
    Dots([i32; 2]),
    Empty,
}

impl Grid {
    fn row(&self) -> [i32; 3] {
        self.cells[0]
    }
}

fn sum(a: [i32; 4]) -> i32 {
    let mut s = 0;
    for x in a {
        s += x;
    }
    s
}

// the caller's array doesn't change
fn bump(mut a: [i32; 4]) -> i32 {
    a[0] += 10;
    a[0]
}

fn first(r: &[i32; 4]) -> i32 {
    r[0]
}

fn id(r: &[i32; 2]) -> [i32; 2] {
    *r
}

fn make(n: i32) -> [i32; 4] {
    [n, n + 1, n + 2, n + 3]
}

fn main() {
    let mut a = [1, 2, 3, 4];
    a[1] = 5;
    a[2] += a[1];
    let b = a;
    a[0] = 9;
    let mut m = [[0; 3]; 2];
    m[1][2] = 7;
    let row = m[1];
    let mut g = Grid { cells: m, size: 2 };
    m[1][0] = 8;
    g.cells[0][1] = 4;
    let r = g.row();
    g.cells[0][1] = 6;
    let t = (b, 1);
    let mut u = t;
    u.0[3] = 0;
    let s = Shape::Dots([3, 4]);
    let d = match s {
        Shape::Dots(p) => p[0] + p[1],
        Shape::Empty => 0,
    };
    // through a reference: `*p` is a copy
    let mut c = [1, 2];
    let p = &c;
    let e = *p;
    c[0] = 9;
    let f = id(&c);
    c[1] = 9;
    let o = Some(c);
    c[0] = 5;
    let h = match &o {
        Some(x) => *x,
        None => [0, 0],
    };
    let k = c.clone();
    c[1] = 7;
    let mut n = 0;
    for row in &g.cells {
        n += row[0];
    }
    let checks = [
        b[0] == 1,
        b[2] == 8,
        a.len() == 4,
        row[0] == 0 && row[2] == 7,
        m[1][0] == 8 && g.cells[1][0] == 0,
        r[1] == 4,
        t.0[3] == 4 && u.0[3] == 0,
        d == 7,
        e[0] == 1 && f[0] == 9 && f[1] == 2,
        h[0] == 9 && k[1] == 9 && c[1] == 7,
        n == 0 && g.size == 2,
        sum(b) == 18 && bump(b) == 11 && b[0] == 1,
        first(&a) == 9 && make(2)[3] == 5,
    ];
    let mut code: usize = 0;
    for k in 0..checks.len() {
        if !checks[k] {
            code = k + 1;
        }
    }
    std::process::exit(code as i32);
}
