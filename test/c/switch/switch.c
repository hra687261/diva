// `switch`: several labels for one case, `default` before other cases, `break` that
// leaves the `switch`, and `continue` that goes to the next iteration of the loop around.

int days(int m) {
  switch (m) {
  case 2:
    return 28;
  default:
    return 31;
  case 4: case 6: case 9: case 11:
    return 30;
  }
}

// the sum of the points of the letters 0..n-1: 0 gives 1, 1 and 2 give 3, 3 is skipped,
// and the others give 2
int points(int n) {
  int s = 0;
  for (int i = 0; i < n; i++) {
    switch (i) {
    case 0:
      s += 1;
      break;
    case 1:
    case 2:
      s += 3;
      break;
    case 3:
      continue;
    default:
      s += 2;
    }
  }
  return s;
}

int main(void) {
  return days(2) + days(4) + days(5) + points(6);
}
