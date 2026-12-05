/* A program of two files: `counter.c` defines `count` and `tick`, and `counter.h`
   declares them. */
#include "counter.h"

/*@ requires 0 <= x && x < 1000;
    ensures \result == x + 1; */
int next(int x) {
  return x + 1;
}

int main(void) {
  tick();
  return next(count);
}
