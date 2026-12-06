pub fn square(x: i32) -> i32 {
    x * x
}

pub fn small_square(x: i8) -> i32 {
    let y = helper(x);
    y * y
}

fn helper(x: i8) -> i32 {
    if x < 0 { 0 - 1 } else { 1 }
}
