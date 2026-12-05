/* The second file of the program `multi_file.c`. */
#include "counter.h"

int count = 10;

/*@ requires 0 <= count && count < 100;
    ensures 1 <= count && count <= 100; */
void tick(void) {
  count = count + 1;
}
