// `main` calls the functions on Vecs of known lengths: the facts at their start still hold

fn sum(v: &Vec<i64>) -> i64 {
    let mut s: i64 = 0;
    let mut i: usize = 0;
    while i < v.len() {
        s = s.wrapping_add(v[i]);
        i += 1;
    }
    s
}

fn same(a: &Vec<i32>, b: &Vec<i32>) -> i32 {
    if a.len() != b.len() {
        return 0;
    }
    let mut i = 0;
    let mut s = 0;
    while i < a.len() {
        s = b[i];
        i += 1;
    }
    s
}

// `b` may be shorter than `a`, though `main` only passes Vecs of the same length
fn bad_same(a: &Vec<i32>, b: &Vec<i32>) -> i32 {
    if a.len() < b.len() {
        return 0;
    }
    let mut i = 0;
    let mut s = 0;
    while i < a.len() {
        s = b[i];
        i += 1;
    }
    s
}

fn main() {
    let v = vec![1, 2];
    let w = vec![3, 4, 5];
    let _ = sum(&vec![1, 2]);
    let u = vec![1, 2, 3];
    let _ = sum(&u);
    let _ = same(&v, &v);
    let _ = same(&v, &w);
    let _ = bad_same(&v, &v);
}
