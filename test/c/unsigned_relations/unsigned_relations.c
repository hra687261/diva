#include <assert.h>
/* Unsigned arithmetic wraps: `x = y + 1` is 0 when `y` is the largest value. So `analyze`
   gets no relation from it, and reports that `x > y` may fail (with `--entry f`). */
int f(unsigned y) {
  unsigned x = y + 1;
  assert(x > y);
  return 0;
}
int main(void) { return f(3); }
