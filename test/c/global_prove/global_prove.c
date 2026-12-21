/* `prove` with global variables. Each function assumes that each global holds an `int`, and
   keeps it so. A contract names a global: its value before the call in `requires`, and after
   the call in `ensures`. A function keeps the globals that it doesn't write. `main` starts from
   the values of the globals. */
int count = 10;
int total;

/*@ requires 0 <= count && count < 100;
    ensures count >= 1; */
void tick(void) {
  count++;
}

/*@ requires 0 <= v && v <= 100 && 0 <= total && total <= 1000;
    ensures \result == total; */
int add(int v) {
  total += v;
  return total;
}

/* An `if` whose branches write a global. */
/*@ requires 0 <= count && count <= 100;
    ensures count >= 1; */
void bump(void) {
  if (count > 0) count = count + 1; else count = 1;
}

/* A loop that changes a global: its invariant names it. */
/*@ requires total >= 0;
    ensures total == 0; */
void reset(void) {
  /*@ loop invariant total >= 0; */
  while (total != 0) {
    if (total > 0) total--; else total = 0;
  }
}

/* Fails: after the first `tick`, `count >= 1` is all that is known, so the second `tick`
   may get `count >= 100`. */
/*@ requires 0 <= count && count < 50; */
void twice(void) {
  tick();
  tick();
}

/* `tick` doesn't write `total`, so `total` is still `0` for `reset`. */
int main(void) {
  tick();
  reset();
  return count + total;
}
