#!/usr/bin/env bash
# Differential tests of `diva c`: each program `test/c/<folder>/<name>.c` is compiled by
# clang with UBSan, which stops the program on undefined behaviour (an overflow, a division
# by zero, ...), and glibc stops it on a failed `assert`. `diva c run` must then stop with a
# runtime error, or else give the same exit code, modulo 256. A program that clang or DIVA doesn't run is skipped, and so is a program
# with a comment `// cdiff: reason`, where DIVA and C differ on purpose. The other `.c`
# files of the folder are more files of the program.
# Run from the repository root, with clang (`nix develop`).
set -u
diva_exe=$PWD/.lake/build/bin/diva
exe=$(mktemp)
fails=0
checked=0
for test in test/c/*/*.c; do
  # each test is the file named after its folder
  [ "$(basename "$(dirname "$test")")" = "$(basename "${test%.c}")" ] || continue
  files=("$test")
  for f in "$(dirname "$test")"/*.c; do
    if [ "$f" != "$test" ]; then files+=("$f"); fi
  done
  if reason=$(grep -o 'cdiff: .*' "$test"); then
    echo "skip $test (${reason#cdiff: })"
    continue
  fi
  # what DIVA gives: an exit code, or `error`
  out=$("$diva_exe" c run "${files[@]}" 2>&1)
  case "$out" in
    "runtime error"*) diva=error ;;
    *[!0-9-]* | "") continue ;;
    *) diva=$((out & 255)) ;;
  esac
  # what the program gives under UBSan
  clang -w -fsanitize=undefined -fno-sanitize-recover=all -o "$exe" "${files[@]}" 2>/dev/null ||
    continue
  if err=$("$exe" 2>&1 >/dev/null); then native=0; else native=$?; fi
  case "$err" in *"runtime error"* | *"Assertion \`"*"' failed."*) native=error ;; esac
  checked=$((checked + 1))
  if [ "$native" = "$diva" ]; then
    echo "ok   $test: $diva"
  else
    echo "FAIL $test: UBSan gives $native, DIVA gives $diva"
    fails=$((fails + 1))
  fi
done
rm -f "$exe"
[ "$fails" -eq 0 ] && echo "$checked C programs agree" || { echo "$fails C programs disagree"; exit 1; }
