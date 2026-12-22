/* `prove` doesn't support yet `\old` on a global in the `ensures` of a function with
   loops. The other commands run. */
int total = 0;

/*@ requires 0 <= n && n <= 100 && 0 <= total && total <= 1000;
    ensures total == \old(total) + n; */
void fill(int n) {
  int i = 0;
  /*@ loop invariant 0 <= i && i <= n; */
  while (i < n) { total = total + 1; i = i + 1; }
}

int main(void) {
  fill(3);
  return total;
}
