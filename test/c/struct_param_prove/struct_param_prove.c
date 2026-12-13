// `prove` on functions with a struct parameter or a struct result. The precondition
// says that a struct is a record of its fields, and that each field is an `int`.

struct point {
  int x;
  int y;
};

/*@ ensures \result >= 0; */
int clampX(struct point p) {
  if (p.x < 0) return 0;
  return p.x;
}

/*@ requires d >= 0 && d <= 10;
    ensures \result >= -10; */
int lowest(struct point p, int d) {
  struct point q = p;
  q.y = d;
  if (q.x < 0) return -d;
  return q.y;
}

/*@ ensures \result == 3; */
int sumOfShifted(void) {
  struct point p = {1, 2};
  return p.x + p.y;
}

// a field can be as large as `int` allows, so `p.x + 1` may overflow
/*@ ensures \result >= 0; */
int next(struct point p) {
  if (p.x < 0) return 0;
  return p.x + 1;
}

int main(void) {
  struct point p = {-3, 4};
  clampX(p);
  lowest(p, 2);
  next(p);
  return sumOfShifted();
}
