// The invariant `n >= 0` is too weak: nothing bounds `n` from above, so Lean can't prove
// that `n - 1` doesn't overflow. The `requires` about `n` don't hold in the loop, which
// changes `n`.
/*@ requires 0 <= n && n <= 1000;
    ensures \result == 0; */
int down(int n) {
  //@ loop invariant n >= 0;
  while (n > 0) {
    n--;
  }
  return n;
}

int main(void) { return down(5); }
