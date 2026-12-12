// A struct without a name, named by a typedef.

typedef struct { int w; int h; } Size;

int width(Size s) { return s.w; }

int main(void) {
  Size s = { 2, 5 };
  return width(s);
}
