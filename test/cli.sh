#!/usr/bin/env bash
# End-to-end tests of `diva`. Run from the repository root: test/cli.sh [--update] [-j N]
#
# Each `test/cli/<folder>/<name>.ml` is a test, one per folder. It is copied to a
# temporary folder, and each command of `commands` is run on it there. The outputs and
# exit codes go to `<name>.out`. `cert` writes the certificate `<name>.lean`, and `prove`
# writes `prove.lean`. The temporary folder is compared with the test's folder. A missing
# `<name>.out` is created. `--update` rewrites all of them.
#
# A test's folder may also have a file `commands`, with more commands to run, one per
# line, and scripts `*.sh` and Rust files `*.rs` that these commands use, such as the
# second program of `equiv`. In `test/c/`, the other `.c` files of
# the folder are more files of the program: each command gets them after `<name>.c`. The
# headers `*.h` of the folder are copied too. DIVA reads the header `x.h` of each file
# `x.c`. If the folder has a `compile_commands.json`, each command gets it instead of the
# files. In `test/ocaml/`, the other `.ml` files of the folder are modules of the program:
# each command gets them before `<name>.ml`, in alphabetical order. DIVA sorts them so
# that each file comes after the files it uses. The `.mli` files are copied too: DIVA
# reads the `.mli` file of each `.ml` file. If the folder has a `dune` file, each command
# gets it instead of the files. Its subfolders are copied too: they may have libraries.
# In `test/rust/`, the other `.rs` files of the folder and its subfolders are the modules
# of the crate. If the folder has a `Cargo.toml`, each command gets it instead of the file.
#
# The tests in `test/ocaml/` are the same, but every command is run as `diva ocaml CMD`:
# they are read by the OCaml frontend. Those in `test/c/` are files `<name>.c`, and every
# command is run as `diva c CMD`: they are read by clang and the C frontend. Those in
# `test/rust/` are files `<name>.rs`, and every command is run as `diva rust CMD`, with
# `print` too: they are read by the Rust frontend. Those in `test/go/` are files
# `<name>.go`, and every command is run as `diva go CMD`, with `print` too. The other
# `.go` files of the folder come after `<name>.go`. If the folder has a `go.mod`, each
# command gets it instead of the files. Then
# `test/diff.sh` runs the programs of `test/diff/` under OCaml and under DIVA, and
# compares their results, and `test/cdiff.sh` compares the programs of `test/c/` under clang
# and UBSan with `diva c run`, and `test/rdiff.sh` compares the programs of `test/rust/`
# under rustc with `diva rust run`, and `test/gdiff.sh` compares the programs of `test/go/`
# under Go with `diva go run`.
#
# The tests run in parallel: `-j 4` runs 4 at a time (by default, as many as there are
# processors).
#
# `--stats` prints the CPU time of the tests' commands in seconds, the heartbeats of their Lean
# checks (`diva --stats`) in thousands, as `maxHeartbeats`, and the tests with the most
# heartbeats. The heartbeats are the same at each run, unlike the time. `--stats=FILE` also
# writes to `FILE` a line `test cpu heartbeats` for each test.
# Lean then checks each file on one thread, so the tests take longer.
set -u
update=""
jobs=$(nproc)
stats=""
statsFile=""
while [ $# -gt 0 ]; do
  case $1 in
    --update) update=--update ;;
    -j) jobs=$2; shift ;;
    --stats) stats=yes ;;
    --stats=*) stats=yes; statsFile=$(realpath -m "${1#--stats=}") ;;
    *) echo "usage: test/cli.sh [--update] [-j N] [--stats[=FILE]]"; exit 2 ;;
  esac
  shift
done
export PATH=$HOME/.elan/bin:$PATH
lake build diva >/dev/null || exit 1
# the OCaml frontend, if dune is installed (`nix develop`). Without it, the tests in
# `test/ocaml/` are skipped.
if command -v dune >/dev/null; then frontend/ocaml/build.sh || exit 1; fi
# the Rust frontend, if cargo is installed (`nix develop`). Without it, the tests in
# `test/rust/` are skipped.
if command -v cargo >/dev/null; then frontend/rust/build.sh || exit 1; fi
# the Go frontend, if go is installed (`nix develop`). Without it, the tests in
# `test/go/` are skipped.
if command -v go >/dev/null; then frontend/go/build.sh || exit 1; fi
diva=$PWD/.lake/build/bin/diva
commands=(run analyze opt hints "cert --check" "prove --check -o prove.lean")
fails=0

# The output of each command on the program $1, run from its folder. $2 is put before
# each command: `ocaml` or nothing.
outputs() {
  local all=("${commands[@]}")
  # `diva rust` and `diva go` also run `print`: their tests show how the frontend
  # translates a program
  if [ "$2" = "rust " ] || [ "$2" = "go " ]; then all=(run print "${commands[@]:1}"); fi
  if [ -f "$(dirname "$1")/commands" ]; then
    mapfile -t -O "${#all[@]}" all <"$(dirname "$1")/commands"
  fi
  # the other files of the program: after a C file, before an OCaml file
  local files=() f
  for f in "$(dirname "$1")"/*.ml; do
    if [ -f "$f" ] && [ "$f" != "$1" ]; then files+=("$(basename "$f")"); fi
  done
  files+=("$(basename "$1")")
  for f in "$(dirname "$1")"/*.c; do
    if [ -f "$f" ] && [ "$f" != "$1" ]; then files+=("$(basename "$f")"); fi
  done
  for f in "$(dirname "$1")"/*.go; do
    if [ -f "$f" ] && [ "$f" != "$1" ]; then files+=("$(basename "$f")"); fi
  done
  # a compilation database, or the `dune` file of an executable, gives the files
  if [ -f "$(dirname "$1")/compile_commands.json" ]; then files=(compile_commands.json); fi
  if [ -f "$(dirname "$1")/dune" ]; then files=(dune); fi
  if [ -f "$(dirname "$1")/Cargo.toml" ]; then files=(Cargo.toml); fi
  if [ -f "$(dirname "$1")/go.mod" ]; then files=(go.mod); fi
  for command in "${all[@]}"; do
    command="$2$command"
    echo "\$ diva $command ${files[*]}"
    # `$command` unquoted: `cert --check` is two arguments
    (cd "$(dirname "$1")" && "$diva" "${statsArgs[@]}" $command "${files[@]}" 2>&1)
    echo "[exit $?]"
    echo
  done
}

# One test: its result goes to the standard output, and its last line is `fail` if it
# failed. $1 is the test, $2 is `--update` or nothing.
one() {
  local test=$1 dir prefix="" work d
  # with `--stats`, the heartbeats of the Lean checks of `outputs` go to a file of `statsdir`
  local statsArgs=()
  if [ -n "$stats" ]; then statsArgs=(--stats "$statsdir/$(echo "$test" | tr / _).hb"); fi
  dir=$(dirname "$test")
  if [ "${test#test/c/}" != "$test" ]; then
    prefix="c "
    if ! command -v clang >/dev/null; then
      echo "skip $test (no clang)"
      return
    fi
  fi
  if [ "${test#test/ocaml/}" != "$test" ]; then
    prefix="ocaml "
    if [ ! -x .lake/build/bin/ocaml-frontend ]; then
      echo "skip $test (no OCaml)"
      return
    fi
  fi
  if [ "${test#test/rust/}" != "$test" ]; then
    prefix="rust "
    if [ ! -x .lake/build/bin/rust-frontend ]; then
      echo "skip $test (no Rust)"
      return
    fi
  fi
  if [ "${test#test/go/}" != "$test" ]; then
    prefix="go "
    if [ ! -x .lake/build/bin/go-frontend ]; then
      echo "skip $test (no Go)"
      return
    fi
  fi
  work=$(mktemp -d)
  cp "$test" "$work"
  if [ "$prefix" = "c " ]; then cp "$dir"/*.c "$dir"/*.h "$dir"/*.json "$work" 2>/dev/null; fi
  if [ "$prefix" = "ocaml " ]; then cp "$dir"/*.ml "$dir"/*.mli "$dir"/dune "$dir"/dune-project "$work" 2>/dev/null; fi
  if [ "$prefix" = "rust " ]; then cp "$dir"/*.rs "$dir"/Cargo.toml "$work" 2>/dev/null; fi
  if [ "$prefix" = "go " ]; then cp "$dir"/*.go "$dir"/go.mod "$work" 2>/dev/null; fi
  cp "$dir"/commands "$dir"/*.sh "$dir"/*.rs "$work" 2>/dev/null
  # the subfolders: the libraries of a dune project, the modules of a crate, or the
  # packages of a Go module
  for d in "$dir"/*/; do if [ -d "$d" ]; then cp -r "$d" "$work"; fi; done
  outputs "$work/$(basename "$test")" "$prefix" >"$work/$(basename "${test%.*}").out"
  # the build folder that `dune describe` creates
  rm -rf "$work/_build"
  if [ "$2" = "--update" ] || [ ! -f "${test%.*}.out" ]; then
    rm -f "$dir"/*.lean
    cp -r "$work"/* "$dir"
    echo "wrote $dir"
  elif d=$(diff -ruN "$dir" "$work"); then
    echo "ok   $test"
  else
    echo "FAIL $test"
    echo "$d"
    echo fail
  fi
  rm -rf "$work"
}

# The tests run in parallel, `jobs` at a time.
# Each one writes its result to a file of `results`. They are printed in order at the end.
results=$(mktemp -d)
# each test is the file named after its folder
tests=()
for test in $(find test/cli test/ocaml test/c test/rust test/go -name "*.ml" -o -name "*.c" -o -name "*.rs" -o -name "*.go" | sort); do
  [ "$(basename "$(dirname "$test")")" = "$(basename "${test%.*}")" ] && tests+=("$test")
done
# On a terminal, a line shows how many tests are done.
progress() {
  [ -t 2 ] || return 0
  echo >>"$results/done"
  printf '\r[%d/%d] %s\033[K' "$(wc -l <"$results/done")" "${#tests[@]}" "$1" >&2
}
# The test $1, with its output in the file $2. With `--stats`, its CPU time goes to a file of
# `statsdir`.
run_one() {
  if [ -n "$stats" ]; then
    local TIMEFORMAT="%U %S"
    { time one "$1" "$update" >"$2" 2>&1; } 2>"$statsdir/$(echo "$1" | tr / _).time"
  else
    one "$1" "$update" >"$2" 2>&1
  fi
}
if [ -n "$stats" ]; then
  statsdir=$(mktemp -d)
  # `time` writes `1.5`, not `1,5`, for `awk`
  export LC_NUMERIC=C
fi
i=0
for test in "${tests[@]}"; do
  while [ "$(jobs -rp | wc -l)" -ge "$jobs" ]; do wait -n; done
  { run_one "$test" "$results/$(printf %03d $i)"; progress "$test"; } &
  i=$((i + 1))
done
wait
[ -t 2 ] && printf '\r\033[K' >&2
rm -f "$results/done"
for r in "$results"/*; do
  if [ "$(tail -n 1 "$r")" = fail ]; then
    sed '$d' "$r"
    fails=$((fails + 1))
  else
    cat "$r"
  fi
done
rm -rf "$results"

# the stats of each test, then the totals and the tests with the most heartbeats
if [ -n "$stats" ]; then
  for test in "${tests[@]}"; do
    n=$statsdir/$(echo "$test" | tr / _)
    cpu=$(awk '{print $1 + $2}' "$n.time" 2>/dev/null)
    hb=$(cat "$n.hb" 2>/dev/null | awk '{s += $2} END {print s + 0}')
    echo "$test ${cpu:-0} $hb"
  done >"$statsdir/all"
  awk '{c += $2; h += $3} END {printf "stats: CPU %.1f s, %d thousand heartbeats\n", c, h}' "$statsdir/all"
  echo "the 10 tests with the most heartbeats:"
  sort -k3 -nr "$statsdir/all" | head -10
  if [ -n "$statsFile" ]; then cp "$statsdir/all" "$statsFile"; fi
  rm -rf "$statsdir"
fi

# the differential tests, if OCaml is installed
if [ -x .lake/build/bin/ocaml-frontend ] && command -v ocaml >/dev/null; then
  test/diff.sh || fails=$((fails + 1))
else
  echo "skip test/diff (no OCaml)"
fi

# the differential tests of C, if clang is installed
if command -v clang >/dev/null; then
  test/cdiff.sh || fails=$((fails + 1))
else
  echo "skip test/cdiff (no clang)"
fi

# the differential tests of Rust, if rustc and the Rust frontend are installed
if [ -x .lake/build/bin/rust-frontend ] && command -v rustc >/dev/null; then
  test/rdiff.sh || fails=$((fails + 1))
else
  echo "skip test/rdiff (no Rust)"
fi

# the differential tests of Go, if go and the Go frontend are installed
if [ -x .lake/build/bin/go-frontend ] && command -v go >/dev/null; then
  test/gdiff.sh || fails=$((fails + 1))
else
  echo "skip test/gdiff (no Go)"
fi

[ "$fails" -eq 0 ] && echo "all passed" || { echo "$fails failed"; exit 1; }
