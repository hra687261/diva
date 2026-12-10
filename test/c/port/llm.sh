#!/usr/bin/env bash
# A stand-in for an LLM, for `diva c port --oracle ./llm.sh`. It reads the question on
# its standard input.
# - First, it writes a port without the `requires`: when `hi < lo`, the results differ.
# - When the question shows Lean's errors, it writes the right port.
question=$(cat)
if grep -q "previous answer was rejected" <<<"$question"; then
  echo '{"rust": "use diva_contracts::requires;\n\n#[requires(lo <= hi)]\nfn clamp(x: i32, lo: i32, hi: i32) -> i32 {\n    if x > hi { hi } else if x < lo { lo } else { x }\n}\n\nfn main() {}\n"}'
else
  echo '{"rust": "fn clamp(x: i32, lo: i32, hi: i32) -> i32 {\n    if x > hi { hi } else if x < lo { lo } else { x }\n}\n\nfn main() {}\n"}'
fi
