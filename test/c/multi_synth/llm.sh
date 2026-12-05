#!/usr/bin/env bash
# A stand-in for an LLM, for `diva c synth --oracle ./llm.sh`. It reads the question on
# its standard input.
# - First, it writes code that clang rejects: a `return` without `;`.
# - When the question shows clang's error, it writes the right code.
question=$(cat)
if grep -q "DIVA can't read the program" <<<"$question"; then
  echo '{"bodies": {"twice": "{ return x + x; }"}}'
else
  echo '{"bodies": {"twice": "{ return x + x }"}}'
fi
