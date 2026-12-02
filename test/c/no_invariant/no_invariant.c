// A loop without a `loop invariant` gets the invariant `True`. That is enough when the
// proof needs nothing from the iterations before. Here the condition bounds `x`, so
// `x * 2` can't overflow. When the loop ends, the condition is false.
/*@ ensures \result <= 0 || \result >= 1000; */
int grow(int x) {
  while (x > 0 && x < 1000) {
    x = x * 2;
  }
  return x;
}
int main(void) { return grow(3); }
