#!/usr/bin/env bash
# A stand-in for an LLM, for `diva c spec --oracle ./llm.sh`. It reads the question on its
# standard input. It answers only if the question shows the file `lib.c` by its name.
question=$(cat)
if grep -q 'lib.c`:' <<<"$question"; then
  echo '{"contracts": {"inc": "/*@ requires 0 <= x && x < 100;\n    ensures \\result == x + 1; */"}}'
else
  echo '{}'
fi
