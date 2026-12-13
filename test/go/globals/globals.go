// Global variables. The global variable `x` is a ref `x` in DIVA: a read of `x` is `!x`,
// and `x = e` is `x := e`. Without a value, it is the zero of its type, as in Go. Each
// function sees the changes of the others, and a loop can change a global variable.
package main

import "os"

var count int32 = 10
var total int32
var done bool

func tick() {
	count++
}

func add(v int32) int32 {
	total += v
	return total
}

func main() {
	tick()
	tick()
	for i := 0; i < 3; i++ {
		add(count)
	}
	done = true
	// a local `count` hides the global variable in its block only
	if done {
		count := int32(100)
		total += count
	}
	os.Exit(int(total + count))
}
