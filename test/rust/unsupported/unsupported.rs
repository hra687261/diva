// Some methods aren't supported yet, such as `pow` with an exponent that isn't a literal:
// the frontend says where.

fn main() {
    let x: i32 = -3;
    let n: u32 = 2;
    std::process::exit(x.pow(n));
}
