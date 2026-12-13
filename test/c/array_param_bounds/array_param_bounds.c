/* `last` reads `a[n]`, one past the end: a failure, which `analyze` finds. */
int last(int a[], int n) { return a[n]; }

int main(void) {
  int a[2] = {1, 2};
  return last(a, 2);
}
// cdiff: UBSan can't see the size of an array parameter, so C may not stop
