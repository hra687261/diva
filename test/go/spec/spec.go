// `sum2` has a contract, and calls `count`, which has none. `diva go spec --oracle
// ./llm.sh` asks the mock LLM `llm.sh` for the contract of `count`, which DIVA writes
// before `count`.
package main

import "os"

func count(n int32) int32 {
	if n <= 0 {
		return 0
	}
	return 1 + count(n-1)
}

//@ requires 0 <= n && n <= 1000
//@ ensures result >= 0
func sum2(n int32) int32 {
	return count(n) + count(n)
}

func main() {
	os.Exit(int(sum2(3)))
}
