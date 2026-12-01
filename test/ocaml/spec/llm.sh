#!/usr/bin/env bash
# A stand-in for an LLM, for `diva ocaml spec --oracle ./llm.sh`. It reads the question on
# its standard input. Its first contract for `double` has no `requires`, so `x + x` may
# overflow. When the question says that it was rejected, it bounds `x`.
question=$(cat)
if grep -q "previous answer was rejected" <<<"$question"; then
  echo '{"contracts": {"double": "(*@ r = double x\n    requires 0 <= x && x <= 2000\n    ensures r = x + x *)"}}'
else
  echo '{"contracts": {"double": "(*@ r = double x\n    ensures r = x + x *)"}}'
fi
