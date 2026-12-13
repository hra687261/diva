// Loop invariants are comments `//@ invariant e` just before a `for`. The invariant holds
// each time the loop tests its condition. `prove` proves each loop as a function whose
// contract is: the invariant, and the `requires` of the function about the locals that
// the loop doesn't change, give the `ensures` of the function.
package main

import "os"

//@ requires 0 <= n && n <= 1000
//@ ensures result == n
func count(n int32) int32 {
	var i int32 = 0
	//@ invariant 0 <= i && i <= n
	for i < n {
		i++
	}
	return i
}

// two locals change in the loop: `i` and `s`. `i` may be `n` when the loop tests its
// condition for the last time.
//
//@ requires 0 <= n && n <= 1000
//@ ensures result == 2 * n
func twice(n int32) int32 {
	var s int32 = 0
	//@ invariant 0 <= i && i <= n
	//@ invariant s == 2 * i
	for i := int32(0); i < n; i++ {
		s += 2
	}
	return s
}

// nested loops: the inner invariant repeats what the inner loop needs from the outer one
//
//@ requires 0 <= n && n <= 100
//@ ensures result == 10 * n
func tens(n int32) int32 {
	var s int32 = 0
	//@ invariant 0 <= i && i <= n && s == 10 * i
	for i := int32(0); i < n; i++ {
		//@ invariant 0 <= j && j <= 10 && 0 <= i && i < n && s == 10 * i + j
		for j := int32(0); j < 10; j++ {
			s++
		}
	}
	return s
}

// a loop in `main`: `prove` proves its invariant in the proof of the program
func main() {
	var s int32 = 0
	//@ invariant 0 <= k && k <= 5 && s == 3 * k
	for k := int32(0); k < 5; k++ {
		s += 3
	}
	os.Exit(int(count(3) + twice(4) + tens(2) + s))
}
