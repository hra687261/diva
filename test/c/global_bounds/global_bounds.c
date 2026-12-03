/* An index out of bounds of a global array is a runtime error. */
int a[2] = {1, 2};

int get(int i) {
  return a[i];
}

int main(void) {
  return get(2);
}
