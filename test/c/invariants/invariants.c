// Loops with a `loop invariant` just before them. `prove` proves each loop as a function
// whose contract is: the invariant, and the `requires` of the function about the names
// that the loop doesn't change, give the `ensures` of the function.
/*@ requires 0 <= n && n <= 1000;
    ensures \result == n; */
int count(int n) {
  int i = 0;
  /*@ loop invariant 0 <= i && i <= n; */
  while (i < n) {
    i = i + 1;
  }
  return i;
}

// two locals change in the loop: `i` and `s`
/*@ requires 0 <= n && n <= 1000;
    ensures \result == 2 * n; */
int twice(int n) {
  int s = 0;
  /*@ loop invariant 0 <= i && i <= n;
      loop invariant s == 2 * i; */
  for (int i = 0; i < n; i++) {
    s = s + 2;
  }
  return s;
}

// the loop changes `n`: the `requires` about `n` don't hold in the loop, so the
// invariant bounds `n` again
/*@ requires 0 <= n && n <= 1000;
    ensures \result == 0; */
int down(int n) {
  //@ loop invariant 0 <= n && n <= 1000;
  while (n > 0) {
    n--;
  }
  return n;
}

// nested loops: the inner invariant repeats what the inner loop needs from the outer one
/*@ requires 0 <= n && n <= 100;
    ensures \result == 10 * n; */
int tens(int n) {
  int s = 0;
  /*@ loop invariant 0 <= i && i <= n && s == 10 * i; */
  for (int i = 0; i < n; i++) {
    /*@ loop invariant 0 <= j && j <= 10 && 0 <= i && i < n && s == 10 * i + j; */
    for (int j = 0; j < 10; j++) {
      s = s + 1;
    }
  }
  return s;
}

// no contract: `prove` gives `steps` the empty contract, and proves that its invariant
// holds and that `steps` doesn't fail
int steps(int n) {
  int i = 0;
  /*@ loop invariant 0 <= i && i <= 100; */
  while (i < n && i < 100) {
    i = i + 1;
  }
  return i;
}

// a loop in `main`: `prove` proves its invariant in the proof of the program. `steps`
// has no contract, so nothing is known of its result: adding it may overflow.
int main(void) {
  steps(7);
  int s = 0;
  /*@ loop invariant 0 <= k && k <= 5 && s == 3 * k; */
  for (int k = 0; k < 5; k++) {
    s = s + 3;
  }
  return count(3) + twice(4) + down(5) + tens(2) + s;
}
