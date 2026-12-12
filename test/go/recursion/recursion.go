// Recursive and mutually recursive functions.
package main

import "os"

func fact(n int) int {
	if n <= 1 {
		return 1
	}
	return n * fact(n-1)
}

func even(n uint) bool {
	if n == 0 {
		return true
	}
	return odd(n - 1)
}

func odd(n uint) bool {
	if n == 0 {
		return false
	}
	return even(n - 1)
}

func main() {
	r := fact(5)
	if even(10) {
		r++
	}
	os.Exit(r)
}
