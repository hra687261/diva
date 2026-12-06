/* The contract of `inc` is in `lib.h`, on its prototype. DIVA reads the header `lib.h` of
   the file `lib.c`, which defines `inc`. */
#include "lib.h"

int main(void) { return inc(41); }
