/* Errors in two files. This file has no newline at its end.
   cdiff: `twice(12)` breaks the `requires` of `twice`, which C doesn't check */
extern int total;
int twice(int x);
int ratio(int n, int d);

int main(void) {
  int a = twice(12);
  int b = ratio(a,
                a - 3);
  return a + b + total;
}