/* Global arrays of `int`s, of constant length. A global array is a top-level `let` before
   the functions: its elements are `0`, as in C, then those of its list. The functions
   read and write its elements. `b` has no list. */
int a[4] = {3, 1, 2};
int b[2];

void bump(int i) {
  a[i] += 10;
}

int sum(void) {
  int s = 0;
  for (int i = 0; i < 4; i++) {
    s += a[i];
  }
  return s;
}

int main(void) {
  bump(1);
  b[1] = sum();
  return b[0] + b[1];
}
