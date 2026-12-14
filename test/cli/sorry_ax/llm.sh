#!/usr/bin/env bash
# A stand-in for an LLM, for `diva prove --oracle ./llm.sh`. It reads the question on
# its standard input, and answers with a proof that uses the axiom `sorryAx`.
question=$(cat)
# the name of the definition of `square` in the Lean file: `square`, its id, then `_fn`
fn=$(grep -o 'square[^ _]*_fn' <<<"$question" | head -n 1)
cat <<JSON
{"proof": [
  "intro va μ ⟨x, hva, hpre⟩",
  "subst hva",
  "simp [$fn, wp, BinOp.denote, List.lookup, callEnv]",
  "exact sorryAx _ false"]}
JSON
