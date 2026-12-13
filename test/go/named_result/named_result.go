// A named result `r` starts as the zero of its type, and `return` without a value gives
// it. `return e` still gives `e`. In an `ensures`, the result is `result` or its name `r`.
package main

import "os"

//@ requires 0 <= n && n <= 1000
//@ ensures r == 2 * n
func double(n int32) (r int32) {
	r = n
	r += n
	return
}

//@ requires 0 <= n && n <= 100
//@ ensures result == 3 * n
func triple(n int32) (r int32) {
	//@ invariant 0 <= i && i <= n && r == 3 * i
	for i := int32(0); i < n; i++ {
		r += 3
	}
	return
}

// `return e` gives `e`, not the named result
//
//@ ensures result == 1 || result == 2
func pick(b bool) (r int32) {
	r = 1
	if b {
		return 2
	}
	return
}

// a named result of type `bool` starts as `false`
//
//@ ensures !result
func never() (ok bool) {
	return
}

func main() {
	s := double(3) + triple(4) + pick(true) + pick(false)
	if never() {
		s = 0
	}
	os.Exit(int(s))
}
