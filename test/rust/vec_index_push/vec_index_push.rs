// `v[i].push(x)` is not supported yet: the new inner `Vec` is written back only to a local
// or a field.

fn main() {
    let mut v = vec![vec![1], vec![2]];
    v[1].push(3);
    std::process::exit(v[1].len() as i32);
}
