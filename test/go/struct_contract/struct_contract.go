// Contracts and loop invariants that read the fields of structs (`p.X`, `s.From.Y`).
package main

import "os"

type Point struct {
	X, Y int32
}

type Segment struct {
	From, To Point
}

//@ requires 0 <= p.X && p.X <= 100 && 0 <= p.Y && p.Y <= 100
//@ ensures result.X == p.Y && result.Y == p.X
func swap(p Point) Point {
	return Point{X: p.Y, Y: p.X}
}

//@ requires 0 <= s.From.Y && s.From.Y <= s.To.Y && s.To.Y <= 100
//@ ensures result == s.To.Y - s.From.Y
func height(s Segment) int32 {
	return s.To.Y - s.From.Y
}

//@ requires 0 <= n && n <= 1000
//@ ensures result == 2 * n
func twice(n int32) int32 {
	c := Point{}
	//@ invariant 0 <= c.X && c.X <= n && c.Y == 2 * c.X
	for c.X < n {
		c.Y += 2
		c.X++
	}
	return c.Y
}

func main() {
	q := swap(Point{X: 1, Y: 2})
	s := Segment{From: Point{Y: 1}, To: Point{Y: 4}}
	os.Exit(int(q.X*10 + q.Y + height(s)))
}
