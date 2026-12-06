#!/usr/bin/env bash
# A stand-in for an LLM, for `diva ocaml spec --oracle ./llm.sh`. It reads the question on
# its standard input, and answers with the contracts of `inc` and `double`. Its first
# contract of `inc` has a `requires` that no `x` meets, so DIVA rejects it. Its second
# contract of `inc` is true. Its contract of `double` has no `requires`, so `x + x` may
# overflow, and Lean rejects it each time.
question=$(cat)
double='"double": "(*@ r = double x ensures r = x + x *)"'
if grep -q "previous answer was rejected" <<<"$question"; then
  echo "{\"contracts\": {\"inc\": \"(*@ r = inc x requires 0 <= x && x <= 1000 ensures r = x + 1 *)\", $double}}"
else
  echo "{\"contracts\": {\"inc\": \"(*@ r = inc x requires x > 0 && x < 0 ensures r = 0 *)\", $double}}"
fi
