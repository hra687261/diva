/* A loop invariant can't use `\old`. */
int total = 0;

/*@ requires n >= 0; */
void fill(int n) {
  int i = 0;
  /*@ loop invariant total == \old(total) + i; */
  while (i < n) { total = total + 1; i = i + 1; }
}

int main(void) {
  fill(3);
  return total;
}
