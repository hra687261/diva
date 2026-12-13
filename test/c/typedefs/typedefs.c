#include <stdint.h>

typedef int myint;
typedef myint meters;
typedef struct P { int x; int y; } P;

/*@ requires a < 100;
    ensures \result == a + 1; */
meters next(meters a) { return a + 1; }

myint first(P p) { myint x = p.x; return x; }

/*@ requires -1000 < a && a < 1000;
    ensures \result == 2 * a; */
int32_t twice(int32_t a) { return 2 * a; }

// a typedef of a struct, as a parameter and as a result
typedef struct P Point;

/*@ requires 0 <= p.y <= 100;
    ensures \result.x == p.y && \result.y == 0; */
Point swapped(Point p) {
  Point q = {p.y, 0};
  return q;
}

int main(void) {
  uint8_t small = 255;
  small = small + 1;
  int32_t t = twice(4);
  P p = { next(t), 3 };
  Point s = swapped(p);
  return p.x + p.y + s.x;
}
