// Slices share the array they come from. `s[a:b]` is a view of the array of `s`, and
// `append` writes in this array while the capacity allows, then copies the elements to a
// new array.
package main

import "os"

// push appends the numbers from 1 to n.
func push(s []int, n int) []int {
	for i := 1; i <= n; i++ {
		s = append(s, i)
	}
	return s
}

func sum(s []int) int {
	t := 0
	for _, v := range s {
		t += v
	}
	return t
}

func main() {
	a := [5]int{1, 2, 3, 4, 5}
	s := a[1:3] // 2, 3, with capacity 4
	s[0] = 20   // a[1] = 20
	t := append(s, 9)
	// `t` has the array of `a`: a[3] = 9
	u := s[1:4] // 3, 9, 5
	var e []int
	e = push(e, 4)
	w := make([]int, 2, 3)
	x := append(w, 7)    // in the array of `w`
	y := append(x, 8, 6) // a new array: `x` doesn't change
	y[0] = 100
	os.Exit(a[1] + a[3] + len(t) + sum(u) + sum(e) + cap(s) + x[0] + x[2] + y[0] + len(y) + cap(y) + w[:3][2])
}
