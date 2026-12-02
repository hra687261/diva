// A loop invariant that can't be read is an error at the place in the file where it
// fails, even before the loop is read: `>>` isn't an operator of contracts.
/*@ requires n >= 0;
    ensures \result == n; */
int count(int n) {
  int i = 0;
  /*@ loop invariant i >> 0; */
  while (i < n) i = i + 1;
  return i;
}
int main(void) { return count(3); }
