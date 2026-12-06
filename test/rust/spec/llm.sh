#!/usr/bin/env bash
# A stand-in for an LLM, for `diva rust spec --oracle ./llm.sh`. It reads the question on
# its standard input. Its first contract for `count` is false: `count(-1)` is 0. When the
# question says that it was rejected, it adds a `requires`.
question=$(cat)
if grep -q "previous answer was rejected" <<<"$question"; then
  echo '{"contracts": {"count": "#[diva_contracts::requires(0 <= n && n <= 1000)]\n#[diva_contracts::ensures(|r| r == n)]"}}'
else
  echo '{"contracts": {"count": "#[diva_contracts::ensures(|r| r == n)]"}}'
fi
