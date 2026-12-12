// A case of `switch` without `break` goes on with the next case.

int level(int n) {
  int r = 0;
  switch (n) {
  case 3:
    r += 100;
  case 2:
    r += 10;
  default:
    r += 1;
    break;
  case 0:
    r = -1;
  }
  return r;
}

int main(void) {
  return level(3) + level(2) + level(7) + level(0);
}
