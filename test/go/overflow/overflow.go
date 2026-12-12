// Go wraps around on overflow. DIVA counts an overflow as a failure, unless `--wrap`.
package main

import "os"

func inc(x int8) int8 {
	return x + 1
}

func main() {
	os.Exit(int(inc(127)))
}
