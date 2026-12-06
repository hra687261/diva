#!/usr/bin/env bash
# A stand-in for an LLM, for `diva rust spec --oracle ./llm.sh`. It reads the question on
# its standard input. Its first invariant, `0 <= i`, isn't enough to prove `r == n`. When
# the question says that it was rejected, it adds `i <= n`.
question=$(cat)
if grep -q "previous answer was rejected" <<<"$question"; then
  echo '{"invariants": {"count": ["diva_contracts::invariant!(0 <= i && i <= n);"]}}'
else
  echo '{"invariants": {"count": ["diva_contracts::invariant!(0 <= i);"]}}'
fi
