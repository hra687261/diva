// Contracts that read a field that the struct doesn't have, or a field of an integer.
package main

import "os"

type Point struct {
	X, Y int32
}

//@ ensures result == p.Z
func get(p Point) int32 {
	return p.X
}

func main() {
	os.Exit(int(get(Point{X: 1, Y: 2})))
}
