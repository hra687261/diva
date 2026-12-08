/* `f(7)` breaks `assert(x < 5)`: `run` stops with a runtime error, and `analyze` says
   where. */
#include <assert.h>

int f(int x) {
  assert(x < 5);
  return x;
}

int main(void) { return f(7); }
