#!/usr/bin/env bash
# A stand-in for an LLM, for `diva rust spec --oracle ./llm.sh`. It reads the question on
# its standard input. It answers only if the question shows the file `lib.rs` by its name.
question=$(cat)
if grep -q 'lib.rs`:' <<<"$question"; then
  echo '{"contracts": {"lib::inc": "#[diva_contracts::requires(0 <= x && x < 100)]\n#[diva_contracts::ensures(|r| r == x + 1)]"}}'
else
  echo '{}'
fi
