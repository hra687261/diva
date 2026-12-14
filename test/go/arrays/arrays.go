// Arrays and slices. A slice shares its elements: `fill` changes `m`.
// `analyze` reports overflows in the sums: it doesn't bound how many times a loop runs.
package main

import "os"

func sum(s []int) int {
	t := 0
	for _, v := range s {
		t += v
	}
	return t
}

func fill(s []int, v int) {
	for i := range s {
		s[i] = v
	}
}

func main() {
	var a [4]int
	a[1] = 5
	a[2] += 3
	a[3]++
	s := []int{1, 2, 3}
	m := make([]int, 3)
	fill(m, 7)
	n := 0
	for i, v := range a {
		n += i * v
	}
	b := [3]int{10, 20}
	os.Exit(sum(s) + sum(m) + n + len(s) + len(a) + b[0] + b[2] + a[1])
}
