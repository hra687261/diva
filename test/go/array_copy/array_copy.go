// Arrays are values: `=`, a call and `return` copy them, also in a struct.
package main

import "os"

type Grid struct {
	Cells [3]int
	N     int
}

// clear changes its copy of `a` only.
func clear(a [3]int) [3]int {
	for i := range a {
		a[i] = 0
	}
	return a
}

// set changes its copy of `g` only.
func set(g Grid, i int, v int) Grid {
	g.Cells[i] = v
	g.N++
	return g
}

func main() {
	a := [3]int{1, 2, 3}
	b := a
	b[0] = 10 // `a` doesn't change
	c := clear(a)
	g := Grid{Cells: a}
	h := set(g, 1, 20)
	h.Cells[2] = 30 // `g` doesn't change
	var m [2][2]int
	m[1][0] = 5
	row := m[1]
	row[1] = 6 // `m` doesn't change
	t := 0
	for i, v := range a {
		a[2] = 100 // `range` reads a copy of `a`
		t += i * v
	}
	os.Exit(a[0] + b[0] + c[1] + g.Cells[1] + h.Cells[1] + h.Cells[2] + h.N + m[1][0] + m[1][1] + row[1] + t + a[2])
}
