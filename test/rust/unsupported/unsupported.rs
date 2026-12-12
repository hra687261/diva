// Casts to `char` aren't supported yet: the frontend says where.

fn main() {
    let x: u8 = 65;
    let c = x as char;
    std::process::exit(c.is_alphabetic() as i32);
}
