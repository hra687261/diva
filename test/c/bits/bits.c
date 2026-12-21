/* `&`, `|`, `^` and shifts by a variable. With the `requires` of `f`, the analysis proves
   each `assert` from the interval of the operation. A shift by at least the width of the
   type fails: `analyze --entry shift` reports that `k` may be 32. */
#include <assert.h>

/*@ requires 0 <= x && x <= 1000 && 0 <= k && k <= 3; */
int f(int x, int k) {
  int a = x & 255;
  int b = x >> k;
  int c = x << k;
  int d = x | 7;
  int e = x ^ k;
  int g = (x - 2000) & (k - 8);
  assert(0 <= a && a <= 255);
  assert(0 <= b && b <= 1000);
  assert(0 <= c && c <= 8000);
  assert(7 <= d && d <= 1023);
  assert(0 <= e && e <= 1023);
  assert(-2048 <= g && g <= 2047);
  return a + b + c + d + e + g;
}

/*@ requires 0 <= k && k <= 32; */
unsigned shift(int k) { return 1u << k; }

/* A rotation: the bits shifted out of `u << k` are lost, as in C. */
unsigned rotate(unsigned u, int k) { return (u << k) | (u >> (32 - k)); }

int main(void) {
  unsigned r = rotate(0x80000001u, 4);
  r ^= 3;
  r <<= 1;
  return f(1000, 3) + (int)shift(4) + (int)(r & 255);
}
