/* `char`, `short`, `long` and their `unsigned` versions, and the conversions between them. */
long big = 3000000000;

/*@ ensures x >= 0 && x < 256 ==> \result == x; */
unsigned char low(int x) {
  return x;
}

int main(void) {
  char c = 'A';
  short s = -1;
  unsigned short us = s;
  long l = big * 2;
  int i = (int) l;
  unsigned long ul = -1;
  signed char sc = (signed char) 200;
  return low(-1) + low(300) + c + us % 100 + (ul == 18446744073709551615UL) + i % 7 + sc;
}
