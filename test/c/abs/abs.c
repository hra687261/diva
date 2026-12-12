// `abs`, `labs` and `llabs` of `<stdlib.h>`. `abs(INT_MIN)` is undefined, so DIVA counts
// it as an overflow.
#include <stdlib.h>

int dist(int a, int b) { return abs(a - b); }

long ldist(long a, long b) { return labs(a - b); }

int main(void) {
  return dist(3, 10) + dist(-4, -1) + (int)ldist(5000000000, 4999999990) + (int)llabs(-7LL);
}
