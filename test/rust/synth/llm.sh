#!/usr/bin/env bash
# A stand-in for an LLM, for `diva rust synth --oracle ./llm.sh`. It reads the question on
# its standard input.
# - First, it writes code that DIVA can't read: an `if` without braces.
# - When the question says so, it writes wrong code: Lean rejects it.
# - When the question shows Lean's errors, it writes the right code.
question=$(cat)
if grep -q "DIVA can't read the program" <<<"$question"; then
  echo '{"bodies": {"max": "a"}}'
elif grep -q "previous answer was rejected" <<<"$question"; then
  echo '{"bodies": {"max": "if a > b { a } else { b }"}}'
else
  echo '{"bodies": {"max": "if a > b a else b"}}'
fi
