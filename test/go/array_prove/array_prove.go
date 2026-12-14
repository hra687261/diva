// `prove` with a local array and a local slice. A contract can't name the length or the
// elements of an array yet, so a function that gets one isn't proved.
// `h` reads `s[3]`, out of bounds, when `i` is 3.
package main

import "os"

//@ requires 0 <= x && x < 100
//@ ensures result == 1 + x
func f(x int) int {
	a := [3]int{1, 2, 3}
	a[1] = x
	return a[0] + a[1]
}

//@ requires 0 <= i && i < 3
//@ ensures result == 7
func g(i int) int {
	s := make([]int, 3)
	s[i] = 7
	return s[i]
}

//@ requires 0 <= i && i <= 3
//@ ensures result == 0
func h(i int) int {
	s := []int{0, 0, 0}
	return s[i]
}

func main() {
	os.Exit(f(1) + g(2) + h(0))
}
