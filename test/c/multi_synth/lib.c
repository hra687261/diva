/* The second file of `multi_synth.c`. */
#include <assert.h>
#include "lib.h"

/*@ requires 0 <= x && x < 100;
    ensures \result == 2 * x; */
int twice(int x) { assert(0); }
