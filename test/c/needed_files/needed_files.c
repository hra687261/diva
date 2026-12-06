/* `main` needs `next` of `lib.c`, but nothing of `unused.c`, which has pointers: DIVA
   reads only `needed_files.c` and `lib.c`. */
int next(int x);

int main(void) { return next(3); }
