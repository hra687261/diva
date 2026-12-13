// `count` has a contract, but Lean can't prove it: the loop has no invariant, so after the
// loop Lean only knows that `i >= n`. `diva go spec --oracle ./llm.sh` asks the mock LLM
// `llm.sh` for an invariant of the loop, which DIVA writes just before the loop.
package main

import "os"

//@ requires 0 <= n && n <= 1000
//@ ensures result == n
func count(n int32) int32 {
	var i int32 = 0
	for i < n {
		i++
	}
	return i
}

func main() {
	os.Exit(int(count(5)))
}
