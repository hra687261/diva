/* The second file of `needed_files.c`. */

/*@ requires 0 <= x && x < 100;
    ensures \result == x + 1; */
int next(int x) { return x + 1; }
