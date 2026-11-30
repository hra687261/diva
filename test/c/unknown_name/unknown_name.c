// A contract may name only the parameters of its function, and `\result` in `ensures`.
/*@ requires y > 0; */
int f(int x) { return x; }
int main(void) { return f(1); }
