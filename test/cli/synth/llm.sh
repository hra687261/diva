#!/usr/bin/env bash
# A stand-in for an LLM, for `diva synth --oracle ./llm.sh`. It reads the question on
# its standard input.
# - First, it writes a function that isn't a stub: `diva` rejects the answer.
# - When the question says so, it writes wrong code: Lean rejects it.
# - When the question shows Lean's errors, it writes the right code.
question=$(cat)
if grep -q "error:" <<<"$question"; then
  echo '{"bodies": {"abs": "if x < 0 then 0 - x else x"}}'
elif grep -q "previous answer was rejected" <<<"$question"; then
  echo '{"bodies": {"abs": "x"}}'
else
  echo '{"bodies": {"neg": "0 - x"}}'
fi
