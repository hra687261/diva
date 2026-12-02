// The invariant is too weak: it says nothing of `s`. So Lean can't prove that `s + 2`
// doesn't overflow, nor that `s == 2 * n` when the loop ends.
/*@ requires 0 <= n && n <= 1000;
    ensures \result == 2 * n; */
int twice(int n) {
  int s = 0;
  //@ loop invariant 0 <= i && i <= n;
  for (int i = 0; i < n; i++) {
    s = s + 2;
  }
  return s;
}

int main(void) { return twice(5); }
