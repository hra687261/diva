// The sum of 1 to n. `sum.rs` is its port to Rust, `shifted.rs` another port, and
// `extra.rs` a wrong one.
/*@ requires 0 <= n && n <= 1000; */
int sum(int n) {
  int s = 0;
  /*@ loop invariant 1 <= i && i <= n + 1 && 0 <= s && s <= 1000 * i; */
  for (int i = 1; i <= n; i++) {
    s += i;
  }
  return s;
}
int main(void) { return sum(3); }
