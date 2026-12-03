/* `unsigned int`: modulo 2^32, and conversions to and from `int`. */
unsigned total = 0;

unsigned hash(unsigned h, int c) {
  return h * 31u + c;
}

int main(void) {
  unsigned u = 0;
  u--;
  int i = -1;
  unsigned v = i;
  for (int k = 0; k < 10; k++) {
    total = hash(total, k);
  }
  u += 3;
  int back = (int) v;
  if (i + 0u > 5u) {
    back = back * 2;
  }
  return (int) (total % 100u) + u + back;
}
