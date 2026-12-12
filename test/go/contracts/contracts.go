// Contracts are comments `//@ requires e` and `//@ ensures e` before a function. In an
// `ensures`, `result` is the result. `prove` proves that each function meets its
// contract, and that `main` doesn't fail, with the overflow checks of the `int32`s.
package main

import "os"

// twice doubles `x`.
//
//@ requires 0 <= x && x <= 1000
//@ ensures result == 2 * x
func twice(x int32) int32 {
	return x * 2
}

//@ requires 0 <= a && a <= 100
//@ requires 0 <= b && b <= 100
//@ ensures result >= a && result >= b
//@ ensures result <= 100
func max(a, b int32) int32 {
	if a > b {
		return a
	}
	return b
}

//@ requires 0 <= n && n <= 1000
//@ ensures 0 <= result && result <= 1000 * n
func sum(n int32) int32 {
	if n == 0 {
		return 0
	}
	return n + sum(n-1)
}

func main() {
	os.Exit(int(twice(3) + max(1, 2) + sum(3)))
}
