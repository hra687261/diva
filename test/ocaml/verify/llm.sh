#!/usr/bin/env bash
# A stand-in for an LLM, for `diva ocaml verify --oracle ./llm.sh`. It reads the question
# on its standard input.
# - For the code of `close`, it writes the right code.
# - For the contract of `abs`, it first writes `ensures r >= 0`. Lean rejects it: `-x`
#   may overflow, and `dist` needs more than `r >= 0`. When the question says that it was
#   rejected, it writes the full contract.
question=$(cat)
if grep -q "have no code yet" <<<"$question"; then
  echo '{"bodies": {"close": "dist a b <= d"}}'
elif grep -q "previous answer was rejected" <<<"$question"; then
  echo '{"contracts": {"abs": "(*@ r = abs x\n    requires x > -10000\n    ensures r >= 0 && (r = x || r = -x) *)"}}'
else
  echo '{"contracts": {"abs": "(*@ r = abs x\n    ensures r >= 0 *)"}}'
fi
