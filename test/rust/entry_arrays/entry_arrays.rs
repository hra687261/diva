// `--entry` with arrays: an argument is any array of its type, with the length of its type.

fn first(a: [i32; 3]) -> i32 {
    a[0]
}

fn get(a: &[i8; 4], i: usize) -> i8 {
    if i < a.len() { a[i] } else { 0 }
}

// may be out of bounds
fn bad(a: [i32; 2], i: usize) -> i32 {
    a[i]
}

// a slice or a `Vec` is a record of an array and integers, and its type ties them to the
// length of the array. A slice also has an offset: `s[0]` reads at `offset + 0`, which the
// linear fact `offset + len <= len(array)` bounds
fn head(s: &[i32]) -> i32 {
    if s.is_empty() { 0 } else { s[0] }
}

fn last(v: Vec<i32>) -> i32 {
    if v.is_empty() { 0 } else { v[v.len() - 1] }
}

struct Bag {
    v: Vec<i32>,
}

fn peek(b: Bag) -> i32 {
    if b.v.is_empty() { 0 } else { b.v[0] }
}

// may be out of bounds
fn bad_slice(s: &[i32], i: usize) -> i32 {
    s[i]
}

fn bad_vec(v: Vec<i32>, i: usize) -> i32 {
    v[i]
}

// `v` may be empty
fn bad_last(v: Vec<i32>) -> i32 {
    v[v.len() - 1]
}

// `i < v.len()`, and `v.len()` is at most the length of the array
fn sum(v: &Vec<i64>) -> i64 {
    let mut s: i64 = 0;
    let mut i: usize = 0;
    while i < v.len() {
        s = s.wrapping_add(v[i]);
        i += 1;
    }
    s
}

// `i` may be `v.len()`
fn bad_sum(v: &Vec<i64>) -> i64 {
    let mut s: i64 = 0;
    let mut i: usize = 0;
    while i <= v.len() {
        s = s.wrapping_add(v[i]);
        i += 1;
    }
    s
}

// After the early return, `a.len() == b.len()` holds in the rest, so `i < a.len()` gives
// `i < b.len()`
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

// `b` may be shorter than `a`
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

fn rows(v: Vec<Vec<i32>>) -> usize {
    v.len()
}

// `&v[1..]` defines the length of `w` as `v.len() - 1`
fn second(v: Vec<i32>) -> i32 {
    if v.len() > 2 {
        let w = &v[1..];
        w[1]
    } else {
        0
    }
}

// `w[1]` may be out of `w`
fn bad_second(v: Vec<i32>) -> i32 {
    if v.len() > 1 {
        let w = &v[1..];
        w[1]
    } else {
        0
    }
}

// `&v[..n]` gives `w.len() = n`, which the loop uses
fn part(v: &[i32], n: usize) -> i32 {
    if n < v.len() {
        let w = &v[..n];
        let mut i = 0;
        let mut s = 0;
        while i < w.len() {
            s = w[i];
            i += 1;
        }
        s
    } else {
        0
    }
}

// `i` may be `w.len()`
fn bad_part(v: &[i32], n: usize) -> i32 {
    if n < v.len() {
        let w = &v[..n];
        let mut i = 0;
        let mut s = 0;
        while i <= w.len() {
            s = w[i];
            i += 1;
        }
        s
    } else {
        0
    }
}

// `&v[1..]` gives `u.len() = v.len() - 1`, which the loop uses
fn tail_sum(v: &[i32]) -> i32 {
    if v.len() > 0 {
        let u = &v[1..];
        let mut i = 0;
        let mut s = 0;
        while i < u.len() {
            s = u[i];
            i += 1;
        }
        s
    } else {
        0
    }
}

// `i` may be `u.len()`
fn bad_tail_sum(v: &[i32]) -> i32 {
    if v.len() > 0 {
        let u = &v[1..];
        let mut i = 0;
        let mut s = 0;
        while i <= u.len() {
            s = u[i];
            i += 1;
        }
        s
    } else {
        0
    }
}

fn main() {}
