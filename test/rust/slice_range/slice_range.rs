// A range out of the bounds of an array panics: `&a[lo..hi]` needs `lo <= hi <= len`.

fn part(a: &[i32; 3], hi: usize) -> usize {
    a[1..hi].len()
}

fn main() {
    let a = [1, 2, 3];
    std::process::exit((part(&a, 3) + part(&a, 4)) as i32);
}
