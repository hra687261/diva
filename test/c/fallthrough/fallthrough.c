// DIVA doesn't support a case of `switch` that goes on to the next one yet.

int main(void) {
  int r = 0;
  switch (r) {
  case 0:
    r = 1;
  case 1:
    r = 2;
    break;
  }
  return r;
}
