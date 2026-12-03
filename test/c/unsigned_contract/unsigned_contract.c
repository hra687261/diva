/* Contracts on `unsigned int`. */

/*@ ensures \result < 10; */
unsigned digit(unsigned x) {
  return x % 10u;
}

/*@ ensures x > 0 ==> \result == x - 1; */
unsigned dec(unsigned x) {
  return x - 1u;
}

int main(void) {
  return digit(dec(0u));
}
