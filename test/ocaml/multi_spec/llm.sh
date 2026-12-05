#!/usr/bin/env bash
# A stand-in for an LLM, for `diva ocaml spec --oracle ./llm.sh`. It reads the question on
# its standard input. It answers only if the question shows the file `lib.ml` by its name.
question=$(cat)
if grep -q 'lib.ml`:' <<<"$question"; then
  echo '{"contracts": {"Lib.inc": "(*@ r = inc x requires 0 <= x && x < 100 ensures r = x + 1 *)"}}'
else
  echo '{}'
fi
