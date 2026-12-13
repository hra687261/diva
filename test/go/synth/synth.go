// `max` has a contract but no code. `diva go synth --oracle ./llm.sh` asks the mock LLM
// `llm.sh` for the code, which DIVA writes in place of `{ panic("todo") }`. Until then,
// `max` panics, in Go and in DIVA.
package main

import "os"

//@ ensures result >= a && result >= b && (result == a || result == b)
func max(a, b int32) int32 { panic("todo") }

func main() {
	os.Exit(int(max(3, 4)))
}
