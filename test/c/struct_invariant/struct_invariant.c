// A loop whose invariant reads the fields of a struct.
struct counter { int i; int s; };

/*@ requires 0 <= n && n <= 1000;
    ensures \result == 2 * n; */
int twice(int n) {
  struct counter c = {0, 0};
  /*@ loop invariant 0 <= c.i && c.i <= n;
      loop invariant c.s == 2 * c.i; */
  while (c.i < n) {
    c.s = c.s + 2;
    c.i = c.i + 1;
  }
  return c.s;
}

int main(void) { return twice(5); }
