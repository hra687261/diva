#!/usr/bin/env bash
# Compares `diva go run --wrap` (an overflow wraps around, as in Go) with `go build` on each
# `test/go/<name>/<name>.go` with the other `.go` files of its folder, or on its folder if it
# has a `go.mod`: same exit code (modulo 256), or a runtime error where Go panics (exit 2).
# `os.Exit(n)` gives `n`, and the end of `main` gives `()`. Skipped: programs DIVA doesn't
# run, and those with a comment `// gdiff: reason`. A program that Go rejects fails.
# Run from the repository root, with go (`nix develop`).
set -u
diva_exe=$PWD/.lake/build/bin/diva
export GOCACHE=$PWD/.lake/build/go
exe=$(mktemp)
fails=0
checked=0
for test in test/go/*/*.go; do
  # each test is the file named after its folder
  [ "$(basename "$(dirname "$test")")" = "$(basename "${test%.go}")" ] || continue
  # the `.go` files of the folder, or a module: its folder, and `diva` gets its `go.mod`
  dir=$(dirname "$test")
  if [ -f "$dir/go.mod" ]; then
    prog=("$dir/go.mod")
    err=$(cd "$dir" && go build -o "$exe" . 2>&1)
  else
    prog=("$dir"/*.go)
    err=$(go build -o "$exe" "${prog[@]}" 2>&1)
  fi
  if [ $? -ne 0 ]; then
    echo "FAIL $test: go rejects it"
    echo "$err"
    fails=$((fails + 1))
    continue
  fi
  if reason=$(grep -o 'gdiff: .*' "$test"); then
    echo "skip $test (${reason#gdiff: })"
    continue
  fi
  # what DIVA gives: an exit code, or `panic`
  out=$("$diva_exe" go run --wrap "${prog[@]}" 2>&1)
  case "$out" in
    "()") diva=0 ;;
    "runtime error"*) diva=panic ;;
    *[!0-9-]* | "") continue ;;
    *) diva=$((out & 255)) ;;
  esac
  # what the program gives
  "$exe" >/dev/null 2>&1
  native=$?
  [ "$native" -eq 2 ] && native=panic
  checked=$((checked + 1))
  if [ "$native" = "$diva" ]; then
    echo "ok   $test: $diva"
  else
    echo "FAIL $test: go gives $native, DIVA gives $diva"
    fails=$((fails + 1))
  fi
done
rm -f "$exe"
[ "$fails" -eq 0 ] && echo "$checked Go programs agree" || { echo "$fails Go programs disagree"; exit 1; }
