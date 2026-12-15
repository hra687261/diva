// Tuples, and the functions of an `impl`: `Counter::new(..)`, and methods with `self`,
// `&self` and `&mut self`. A method with `&mut self` gives its result and the new value of
// `self`, which the call writes back to the receiver: `c` in `c.tick()`, `p.b` in
// `p.b.tick()`.

struct Counter {
    n: i32,
    step: i32,
}

impl Counter {
    fn new(step: i32) -> Self {
        Self { n: 0, step }
    }

    fn get(&self) -> i32 {
        self.n
    }

    fn tick(&mut self) {
        self.n += self.step;
    }

    // the value before the change
    fn add(&mut self, k: i32) -> i32 {
        let old = self.n;
        if k < 0 {
            return old;
        }
        self.n += k;
        old
    }

    fn twice(self) -> Counter {
        Counter { n: 2 * self.n, step: self.step }
    }
}

enum Dir {
    Left,
    Right,
}

impl Dir {
    fn flip(&self) -> Dir {
        match self {
            Dir::Left => Dir::Right,
            Dir::Right => Dir::Left,
        }
    }

    fn sign(&self) -> i32 {
        match self {
            Self::Left => -1,
            Self::Right => 1,
        }
    }
}

struct Pair {
    a: Counter,
    b: Counter,
}

fn div_rem(a: i32, b: i32) -> (i32, i32) {
    (a / b, a % b)
}

fn swap(p: (i32, bool)) -> (bool, i32) {
    (p.1, p.0)
}

fn main() {
    let mut c = Counter::new(3);
    c.tick();
    c.tick(); // 6
    let old = c.add(4); // 6, and `c.n` is 10
    let same = c.add(-1); // 10
    let d = c.twice(); // 20
    let mut p = Pair { a: Counter::new(1), b: Counter::new(5) };
    p.b.tick(); // 5
    let (q, r) = div_rem(17, 5); // 3, 2
    let mut t = (1, 2);
    t.0 += 10; // (11, 2)
    let (flag, k) = swap((7, true));
    let mut e = p.a.get(); // 0
    if flag {
        e = k; // 7
    }
    let s = match div_rem(9, 3) {
        (3, 0) => 1,
        (_, 0) => 2,
        _ => 3,
    };
    std::process::exit(old + same + d.get() + p.b.get() + q + r + t.0 + t.1 + e + s + Dir::Left.flip().sign()); // 68
}
