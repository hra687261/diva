// A contract may be written on the prototype, in `//@` lines, or with ordinary comments
// and preprocessor lines between it and the function. Each `requires` here is broken by a
// call in `main`, and `analyze` reports it.

/*@ requires x > 0; */
int on_prototype(int x);

//@ requires y > 0;
//@ ensures \result == 10 / y;
int line_comments(int y) { return 10 / y; }

/*@ requires z > 0; */
/* an ordinary comment */
#define TEN 10
int comment_after(int z) { return 10 / z; }

int on_prototype(int x) { return 10 / x; }

int main(void) { return on_prototype(0) + line_comments(0) + comment_after(0); }
