/* `\old(e)` in an `ensures`: the value of `e` before the call. */
int count = 0;

/*@ requires 0 <= count && count < 100;
    ensures count == \old(count) + 1; */
void tick(void) {
  count++;
}

/* `tick` says how much `count` grows, so two calls add 2. */
/*@ requires 0 <= count && count < 50;
    ensures count == \old(count) + 2; */
void twice(void) {
  tick();
  tick();
}

/* Fails: `count` grows by 1, not by 2. */
/*@ requires 0 <= count && count < 100;
    ensures count == \old(count) + 2; */
void wrong(void) {
  count = count + 1;
}

int main(void) {
  twice();
  return count;
}
