// `for i := range n` (Go 1.22) runs its body for `i` from `0` to `n - 1`. `n` is computed
// once. A write to `i` in the body doesn't change the next iteration. In an invariant, `i`
// is the next value of the counter: `n` after the last iteration.
package main

import "os"

//@ requires 0 <= n && n <= 1000
//@ ensures result == 2 * n
func twice(n int32) int32 {
	var s int32 = 0
	//@ invariant 0 <= i && i <= n && s == 2 * i
	for i := range n {
		s += 2
		i += 100
	}
	return s
}

func main() {
	os.Exit(int(twice(5)))
}
