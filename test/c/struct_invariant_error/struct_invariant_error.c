// A loop invariant that reads a field of an `int`: the error names its type.
int count(int n) {
  int i = 0;
  /*@ loop invariant 0 <= i.x; */
  while (i < n) i = i + 1;
  return i;
}

int main(void) { return count(3); }
