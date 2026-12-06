/* `f(0)` always breaks `assert(x > 0)`: the code after it never runs, and `10 / x` gets no
   message. With `--entry f`, the `assert` may fail, and `10 / x` is checked with `x > 0`. */
#include <assert.h>
int f(int x) {
  assert(x > 0);
  return 10 / x;
}
int main(void) { return f(0); }
