// An invariant may only name the locals in scope at the start of the body of its loop:
// `t` is defined in the body.
package main

func main() {
	s := 0
	//@ invariant t >= 0
	for i := 0; i < 3; i++ {
		t := i
		s += t
	}
}
