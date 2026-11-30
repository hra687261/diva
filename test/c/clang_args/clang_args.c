// `N` is defined on the command line: `--clang-args -DN=5` gives clang `-DN=5`. Without it,
// clang stops: `N` isn't declared.
int main(void) { return N * 2; }
