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

struct point { int x; int y; };

int norm1(struct point p) { return p.x + p.y; }

// A struct has one flag per field. Both fields are set before `p` is passed whole.
int full(void) {
  struct point p;
  p.x = 1;
  p.y = 2;
  return norm1(p);
}

// `p.y` is never set.
int half(void) {
  struct point p;
  p.x = 1;
  return p.x + p.y;
}

// `q = p` copies all of `p`, so all its fields must be set. C only fails on reading `p.y`.
int copy(void) {
  struct point p, q;
  p.x = 3;
  q = p;
  return q.x;
}

// An array has one flag per element. `elem(1)` reads `a[1]`, which is never set.
int elem(int k) {
  int a[3];
  a[0] = 1;
  a[2] = 3;
  return a[k];
}

int first(int a[]) { return a[0]; }

// An array parameter gets the flags of the array of the caller: `first` reads `b[0]`.
int param(void) {
  int b[2];
  b[1] = 4;
  return first(b);
}

int main(void) {
  return g(0) + h(3) + k(2) + full() + elem(0) + f(0) + half() + copy() + elem(1) + param();
}
