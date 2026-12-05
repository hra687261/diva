#!/usr/bin/env bash
# A stand-in for an LLM, for `diva ocaml synth --oracle ./llm.sh`. It reads the question on
# its standard input.
# - First, it writes code that OCaml rejects: `x +`.
# - When the question shows OCaml's error, it writes the right code.
question=$(cat)
if grep -q "DIVA can't read the program" <<<"$question"; then
  echo '{"bodies": {"Lib.twice": "x + x"}}'
else
  echo '{"bodies": {"Lib.twice": "x +"}}'
fi
