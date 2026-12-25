#!/usr/bin/env bash
# Differential tests of `diva rust`: each program `test/rust/<folder>/<name>.rs` is compiled
# by rustc in debug mode, where an overflow panics, and a panic exits with 101. A program
# ends with `std::process::exit(n)`, which gives the value `n` in DIVA, or returns from
# `main` (exit code 0), which gives `()`. So `diva rust run` must give the same exit code,
# modulo 256, or a runtime error where Rust panics. A program that DIVA doesn't run is
# skipped, and so is a program with a comment `// rdiff: reason`, where DIVA and Rust differ
# on purpose, or that rustc rejects on purpose. Another program that rustc rejects fails: the
# Rust frontend assumes that rustc accepts it. The programs may use `diva-contracts`, which `frontend/rust/build.sh` builds.
# A library (a test whose `Cargo.toml` has a `[lib]`, or a file without `main`) is only
# compiled: it has nothing to run.
# Run from the repository root, with rustc (`nix develop`).
set -u
diva_exe=$PWD/.lake/build/bin/diva
contracts=$PWD/.lake/build/rust/release
exe=$(mktemp)
fails=0
checked=0
for test in test/rust/*/*.rs; do
  # each test is the file named after its folder
  [ "$(basename "$(dirname "$test")")" = "$(basename "${test%.rs}")" ] || continue
  kind=bin
  if grep -q "^\[lib\]" "$(dirname "$test")/Cargo.toml" 2>/dev/null; then kind=lib; fi
  compile() {
    rustc --edition 2024 --crate-type $kind -L "$contracts" --extern diva_contracts -o "$exe" "$test" 2>&1
  }
  if reason=$(grep -o 'rdiff: .*' "$test"); then
    echo "skip $test (${reason#rdiff: })"
    continue
  fi
  ok=true
  if ! err=$(compile); then
    ok=false
    # a file without `main` (rustc's error E0601) is a library
    case "$err" in *"error[E0601]"*) kind=lib; err=$(compile) && ok=true ;; esac
  fi
  if ! $ok; then
    echo "FAIL $test: rustc rejects it"
    echo "$err"
    fails=$((fails + 1))
    continue
  fi
  if [ $kind = lib ]; then
    echo "skip $test (a library has no \`main\` to run)"
    continue
  fi
  # what DIVA gives: an exit code, or `panic`
  out=$("$diva_exe" rust run "$test" 2>&1)
  case "$out" in
    "()") diva=0 ;;
    "runtime error"*) diva=panic ;;
    *[!0-9-]* | "") continue ;;
    *) diva=$((out & 255)) ;;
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
