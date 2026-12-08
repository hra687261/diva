/* `assert(c)` of <assert.h> is DIVA's `assert c`. After it, `c` holds. So `10 / x` can't
   divide by zero after `assert(x > 0)`. After `assert(x != 0)`, `analyze` still says that it
   may: `x` gets one interval, and `x != 0` doesn't make it smaller. */
#include <assert.h>

int pos(int x) {
  assert(x > 0);
  return 10 / x;
}

int nonzero(int x) {
  assert(x != 0);
  return 10 / x;
}

int main(void) { return pos(2) + nonzero(5); }
