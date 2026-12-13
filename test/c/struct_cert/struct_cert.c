// `cert` on a program with structs. The analysis knows the fields of each struct, so
// the certificate proves that reading and writing them doesn't fail.

struct point {
  int x;
  int y;
};

struct segment {
  struct point from;
  struct point to;
};

// with `--entry getX`, `p` is any struct point: `p.x` is any `int`
int getX(struct point p) { return p.x; }

// with `--entry nextX`, `p.x + 1` may overflow, since `p.x` may be the largest `int`
int nextX(struct point p) { return p.x + 1; }

int width(struct segment s) {
  return s.to.x - s.from.x;
}

int main(void) {
  struct segment s = {{1, 2}, {5, 2}};
  s.to.y = 7;
  struct point p = s.to;
  return width(s) + getX(p) + p.y;
}
