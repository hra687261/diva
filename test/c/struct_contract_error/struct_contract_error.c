// A contract that reads a field that the struct doesn't have: `p.z`.

struct point {
  int x;
  int y;
};

/*@ ensures \result == p.z; */
int getX(struct point p) {
  return p.x;
}

int main(void) {
  struct point p = {1, 2};
  return getX(p);
}
