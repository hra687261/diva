// Two structs whose fields have the same names, in a different order.
struct point { int x; int y; };
typedef struct { int y; int x; } swapped;

/*@ requires 0 <= p.x <= 10 && 0 <= p.y <= 10;
    ensures \result.x == p.x && \result.y == p.y; */
swapped swap(struct point p) {
  swapped q = {p.y, p.x};
  return q;
}

int main(void) {
  struct point p = {1, 2};
  swapped q = swap(p);
  return q.x * 10 + q.y;
}
