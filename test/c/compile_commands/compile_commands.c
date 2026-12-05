/* A program given as its compilation database, `compile_commands.json`. `LIMIT` is
   defined there, by the flags of this file. */
// cdiff: `LIMIT` is defined in `compile_commands.json`, which clang doesn't read here
int next(int x);

int main(void) { return next(LIMIT); }
