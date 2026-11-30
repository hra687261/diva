#!/usr/bin/env bash
# A stand-in for an LLM, for `diva spec --oracle ./llm.sh`. It reads the question on
# its standard input. Its first contract for `double` is false: `double (-1)` is -2.
# When the question says that it was rejected, it adds `requires x >= 0`.
question=$(cat)
if grep -q "previous answer was rejected" <<<"$question"; then
  echo '{"contracts": {"double": "(*@ r = double x\n    requires x >= 0\n    ensures r >= 0 *)"}}'
else
  echo '{"contracts": {"double": "(*@ r = double x\n    ensures r >= 0 *)"}}'
fi
