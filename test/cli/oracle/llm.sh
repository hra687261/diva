#!/usr/bin/env bash
# A stand-in for an LLM, for `diva analyze --oracle ./llm.sh`. It reads the question on
# its standard input. It runs once per question, so it learns what happened from the
# question only:
# - first, it answers with text, which isn't in the format, so `diva` rejects it
# - when told that its answer isn't in the format, it gives a wrong fact, which the
#   checker rejects
# - when told that the checker rejected its fact, it gives the right fact.
question=$(cat)
# the name of the result of `f`, as the question writes it: `$f#` and its id
res=$(grep -o '\$f#[0-9]*' <<<"$question" | head -n 1)
if grep -q "the checker rejected" <<<"$question"; then
  echo "{\"facts\": [{\"about\": \"$res\", \"holds\": \"10 <= v && v <= 12\"}]}"
elif grep -q "isn't in the format" <<<"$question"; then
  echo "{\"facts\": [{\"about\": \"$res\", \"holds\": \"10 <= v && v <= 11\"}]}"
else
  echo 'I think `f` returns a value between 10 and 11.'
fi
