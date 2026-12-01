#!/usr/bin/env bash
# A stand-in for an LLM, for `diva ocaml synth --oracle ./llm.sh`. It reads the question
# on its standard input.
# - First, it writes code that OCaml rejects: an `if` without `else` is a `unit`.
# - When the question shows OCaml's error, it writes wrong code: Lean rejects it.
# - When the question shows Lean's errors, it writes the right code.
question=$(cat)
if grep -q "DIVA can't read the program" <<<"$question"; then
  echo '{"bodies": {"max": "a"}}'
elif grep -q "previous answer was rejected" <<<"$question"; then
  echo '{"bodies": {"max": "if a > b then a else b"}}'
else
  echo '{"bodies": {"max": "if a > b then a"}}'
fi
