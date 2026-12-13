// Structs are records. A literal leaves out fields (they are zero), and may give them in
// another order: Go computes the values in the order of the text. `p.X = v`, `p.X += v`
// and `p.X++` give a new struct to `p`, nested fields too (`s.From.Y = 3`).
package main

import "os"

type Point struct {
	X, Y int32
}

type Segment struct {
	From, To Point
}

// origin is a global variable: its fields change through `origin.X = v`.
var origin Point

var calls int32

// next counts its calls: its result shows in which order the literal computes its values.
// `analyze` doesn't bound the counter `calls`, so it reports overflows.
func next() int32 {
	calls++
	return calls
}

func swap(p Point) Point {
	return Point{X: p.Y, Y: p.X}
}

func height(s Segment) int32 {
	return s.To.Y - s.From.Y
}

func main() {
	p := Point{1, 2}
	q := swap(p)
	var s Segment
	s.From.Y = 3
	s.To = Point{Y: 10}
	s.To.Y += 2
	q.X++
	// `Y` gets `1` and `X` gets `2`
	r := Point{Y: next(), X: next()}
	origin.X = 7
	os.Exit(int(q.X*10 + q.Y + height(s) + r.X*10 + r.Y + origin.X))
}
