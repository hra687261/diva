// cdiff: C gives no error: reading a local that isn't set is undefined, and UBSan doesn't check it
// `f(0)` reads `x`, which is never set: DIVA reports the read.
int f(int c) {
  int x;
  if (c) x = 1;
  return x;
}

// `x` is set on both branches, so each read has a value.
int g(int c) {
  int x;
  if (c > 0) x = 1; else x = 2;
  return x;
}

// `s` is set before the loop: its reads in the loop aren't checked.
int h(int n) {
  int s;
  s = 0;
  for (int i = 0; i < n; i++) s += i;
  return s;
}

// `s` is set in the loop only: `k(2)` reads it after two turns, so it has a value.
int k(int n) {
  int s;
  for (int i = 0; i < n; i++) s = i;
  return s;
}

int main(void) { return g(0) + h(3) + k(2) + f(0); }
