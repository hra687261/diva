// Some uses of methods aren't supported yet, such as a `checked_add` whose result is
// stored before it is used: the frontend says where.

fn main() {
    let x: i32 = -3;
    let s = x.checked_add(2);
    std::process::exit(s.unwrap());
}
