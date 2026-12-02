// A loop without a `loop invariant` gets the invariant `True`, with the types of the
// locals: `x` is an `int`. That is enough when the proof needs nothing else from the
// iterations before.

// `x / 2` can't overflow. When the loop ends, the condition is false, so `x <= 0`.
/*@ ensures \result <= 0; */
int halve(int x) {
  while (x > 0) {
    x = x / 2;
  }
  return x;
}

// the condition bounds `x`, so `x * 2` can't overflow
/*@ ensures \result <= 0 || \result >= 1000; */
int grow(int x) {
  while (x > 0 && x < 1000) {
    x = x * 2;
  }
  return x;
}

int main(void) {
  halve(37);
  return grow(3);
}
