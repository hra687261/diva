// Structs: a struct is the tuple of its fields, in the order of the struct, as an OCaml
// record. Assigning a field gives the local a new struct.

struct point {
  int x;
  int y;
};

struct segment {
  struct point from;
  struct point to;
};

// a struct as a parameter and as a result
struct point shift(struct point p, int d) {
  struct point q = {.y = p.y + d, .x = p.x + d};
  return q;
}

int length(struct segment s) {
  return (s.to.x - s.from.x) + (s.to.y - s.from.y);
}

int main(void) {
  struct point p = {1, 2};
  // a copy: changing `p` after doesn't change `q`
  struct point q = p;
  p.x = 5;
  // fields of fields, and the fields without a value are 0
  struct segment s = {.to = shift(p, 1)};
  s.to.y = 10;
  s.from.x++;
  s.from.y += 2;
  // `q.y` is 2: the division can't fail
  return length(s) + 100 / q.y;
}
