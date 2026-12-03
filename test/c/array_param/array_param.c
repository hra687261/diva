/* An array parameter isn't supported yet: only local arrays are. */
int first(int a[]) { return a[0]; }

int main(void) {
  int a[2] = {1, 2};
  return first(a);
}
