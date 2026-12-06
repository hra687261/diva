#!/usr/bin/env bash
# Differential tests of `diva rust`: each program `test/rust/<folder>/<name>.rs` is compiled
# by rustc in debug mode, where an overflow panics, and a panic exits with 101. A program
# ends with `std::process::exit(n)`, or returns from `main` (exit code 0). DIVA gives the
# value `(Exit n)` or `()`. So `diva rust run` must give the same exit code, modulo 256, or
# a runtime error where Rust panics. A program that DIVA doesn't run is skipped. A program
# that rustc rejects fails: the Rust frontend assumes that rustc accepts it.
# Run from the repository root, with rustc (`nix develop`).
set -u
diva_exe=$PWD/.lake/build/bin/diva
exe=$(mktemp)
fails=0
checked=0
for test in test/rust/*/*.rs; do
  # each test is the file named after its folder
  [ "$(basename "$(dirname "$test")")" = "$(basename "${test%.rs}")" ] || continue
  if ! err=$(rustc --edition 2024 -o "$exe" "$test" 2>&1); then
    echo "FAIL $test: rustc rejects it"
    echo "$err"
    fails=$((fails + 1))
    continue
  fi
  # what DIVA gives: an exit code, or `panic`
  out=$("$diva_exe" rust run "$test" 2>&1)
  case "$out" in
    "(Exit "*) n=${out#"(Exit "}; n=${n%")"}; diva=$((n & 255)) ;;
    "()") diva=0 ;;
    "runtime error"*) diva=panic ;;
    *) continue ;;
  esac
  # what the program gives in a debug build
  "$exe" >/dev/null 2>&1
  native=$?
  [ "$native" -eq 101 ] && native=panic
  checked=$((checked + 1))
  if [ "$native" = "$diva" ]; then
    echo "ok   $test: $diva"
  else
    echo "FAIL $test: rustc gives $native, DIVA gives $diva"
    fails=$((fails + 1))
  fi
done
rm -f "$exe"
[ "$fails" -eq 0 ] && echo "$checked Rust programs agree" || { echo "$fails Rust programs disagree"; exit 1; }
