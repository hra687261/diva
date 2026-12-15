// Enums, `match`, `if let`, `Option`, `Result` and `?`.
// `analyze` knows which variants a value may be: `side` has no failure, though its last
// arm is the only one left.

enum Shape {
    Circle(i32),
    Rect { w: i32, h: i32 },
    Empty,
}

fn area(s: Shape) -> i32 {
    match s {
        Shape::Circle(r) => 3 * r * r,
        Shape::Rect { w, h } => w * h,
        Shape::Empty => 0,
    }
}

fn side(s: Shape) -> i32 {
    match s {
        Shape::Rect { w, .. } if w > 10 => 10,
        Shape::Rect { w, h: _ } => w,
        Shape::Circle(_) | Shape::Empty => 0,
    }
}

fn half(x: i32) -> Option<i32> {
    if x % 2 == 0 { Some(x / 2) } else { None }
}

// `None` if one of the halvings fails
fn quarter(x: i32) -> Option<i32> {
    let h = half(x)?;
    half(h)
}

fn parse_digit(c: char) -> Result<u32, i32> {
    if c.is_ascii_digit() { Ok(c as u32 - '0' as u32) } else { Err(-1) }
}

fn sum_digits(a: char, b: char) -> Result<u32, i32> {
    Ok(parse_digit(a)? + parse_digit(b)?)
}

fn code(n: u8) -> i32 {
    match n {
        0 => 1,
        1 | 2 => 2,
        _ => 3,
    }
}

fn main() {
    let mut r = area(Shape::Circle(2)) + area(Shape::Rect { w: 2, h: 3 }) + area(Shape::Empty); // 12 + 6
    r += side(Shape::Rect { h: 1, w: 20 }) + side(Shape::Rect { w: 4, h: 1 }) + side(Shape::Empty); // 10 + 4
    r += quarter(12).unwrap_or(0) + quarter(6).unwrap_or(100); // 3 + 100
    if let Some(q) = quarter(8) {
        r += q; // 2
    }
    if half(3).is_none() {
        r += 1;
    }
    match sum_digits('4', '5') {
        Ok(s) => r += s as i32, // 9
        Err(e) => r += e,
    }
    if sum_digits('4', 'x').is_err() {
        r += 1;
    }
    r += code(0) + code(2) + code(9); // 6
    r += half(10).expect("even"); // 5
    std::process::exit(r - 100); // 59
}
