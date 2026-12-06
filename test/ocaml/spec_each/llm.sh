#!/usr/bin/env bash
# A stand-in for an LLM, for `diva ocaml spec --oracle ./llm.sh`. It reads the question on
# its standard input, and answers with the contracts of `inc` and `double`. Its contract
# of `inc` is true. Its contract of `double` has no `requires`, so `x + x` may overflow,
# and Lean rejects it each time.
double='"double": "(*@ r = double x ensures r = x + x *)"'
echo "{\"contracts\": {\"inc\": \"(*@ r = inc x requires 0 <= x && x <= 1000 ensures r = x + 1 *)\", $double}}"
