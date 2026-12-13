// Contracts that read the fields of structs: `p.x` is the field `x` of the parameter
// `p`, and `\result.x` the field `x` of the result.

struct point {
  int x;
  int y;
};

struct segment {
  struct point from;
  struct point to;
};

/*@ requires 0 <= p.x <= 100;
    ensures \result == p.x + 1; */
int nextX(struct point p) {
  return p.x + 1;
}

/*@ requires 0 <= d <= 10;
    ensures \result.x == p.x && \result.y == d; */
struct point withY(struct point p, int d) {
  p.y = d;
  return p;
}

/*@ requires s.from.x <= s.to.x && 0 <= s.from.x && s.to.x <= 1000;
    ensures 0 <= \result <= 1000; */
int width(struct segment s) {
  return s.to.x - s.from.x;
}

// the contract is wrong: `p.y` may be negative
/*@ ensures \result >= 0; */
int getY(struct point p) {
  return p.y;
}

int main(void) {
  struct point p = {3, 4};
  struct segment s = {p, {10, 0}};
  struct point q = withY(p, 7);
  getY(q);
  return nextX(p) + width(s) + q.y;
}
