# DIVA

DIVA is a prototype verification platform written in Lean 4. Its frontends
translate each language into one core language, whose semantics is defined in
Lean. Its analyses work on that core, and their results are theorems about that
semantics, in Lean files checked by the Lean kernel.

Currently, DIVA supports subsets of C, OCaml, Rust and Go. More frontends are
planned, such as C++, Python and Ada.

DIVA can:
- run programs;
- prove the absence of runtime errors (division by zero, failed `assert`, type
  errors, uncaught exceptions, integer overflow);
- prove that functions meet their contracts;
- optimise programs, and prove that the optimised program is equivalent to the
  original.

Contracts are written in a subset of [ACSL](https://frama-c.com/html/acsl.html)
for C, a subset of [Gospel](https://ocaml-gospel.github.io/gospel/) for OCaml,
attributes of the crate [diva-contracts](frontend/rust/diva-contracts) for Rust, and
[`//@` comments](frontend/go/contract.go) for Go.

```mermaid
%%{init: {"flowchart": {"wrappingWidth": 400}}}%%
flowchart TD
  ml["<center>OCaml files<br/>OCaml frontend</center>"] --> core
  c["<center>C files<br/>clang, <code>C.lean</code></center>"] --> core
  rs["<center>Rust files<br/>Rust frontend (syn)</center>"] --> core
  go["<center>Go files<br/>Go frontend (go/types)</center>"] --> core
  d["<center>DIVA file<br/><code>Parser.lean</code></center>"] --> core
  core["<center>Core program<br/><code>Ast.lean</code>, <code>Semantics.lean</code></center>"] --> run["<center>Interpreter<br/><code>run</code></center>"]
  core --> wp["<center>Deductive verification (WP)<br/><code>prove</code></center>"]
  core --> absint["<center>Abstract interpreter<br/><code>analyze</code>, <code>cert</code></center>"]
  absint -- "inferred contracts<br/>(<code>prove --infer</code>)" --> wp
  absint -- "proved values" --> opt["<center>Optimiser<br/><code>opt</code></center>"]
  oracle(["<center>Oracle<br>(e.g. an LLM)</center>"]) -. "hints" .-> absint
  oracle -. "contracts, bodies" .-> wp
  wp --> lean["<center>Lean file</center>"]
  absint --> lean
  opt --> lean
  lean --> kernel["<center>Lean kernel</center>"]
  %% invisible links to make the figure prettier: WP under the core program, the Lean file between WP and the optimiser, and the oracle next to the core program
  run ~~~ wp
  run ~~~ lean
  ml & c & rs & go & d ~~~ oracle
```

## Build

First, once, with [Nix](https://nixos.org/download/) installed: download the tools that
DIVA needs (Lean, its libraries, OCaml, dune, clang, Rust and Go), and open a shell with them.
```bash
make init
```

Then, in the shell, build `diva`, in `.lake/build/bin/diva`, and the OCaml, Rust and Go
frontends that `diva ocaml`, `diva rust` and `diva go` use.
```bash
make
```

Without Nix, install [`elan`](https://github.com/leanprover/elan) (it installs Lean), OCaml 5.4,
`dune` (for example with [`opam`](https://opam.ocaml.org/doc/Install.html)), `clang`, and
Rust (`cargo`) and Go.
Then run `make`.

## Example

Given the test [buggy.ml](test/cli/buggy/buggy.ml):
```ocaml
let rec count l = match l with [] -> 0 | _ :: t -> 1 + count t
let rec sum l = match l with [] -> 0 | x :: xs -> x + sum xs
let average l = sum l / count l

let a = average [1; 2; 3]
let b = average []
;;
a + b
```
After `make`:
```
$ .lake/build/bin/diva analyze test/cli/buggy/buggy.ml
test/cli/buggy/buggy.ml:7:17-31: `sum l / count l`: possible division by zero (divisor: 0) (in the call `average []`)
    7 | let average l = sum l / count l
      |                 ^^^^^^^^^^^^^^^
```

In C, with contracts in ACSL, as in [contracts.c](test/c/contracts/contracts.c):
```c
/*@ requires 0 <= x && x <= 1000;
    ensures \result == 2 * x; */
int twice(int x) { return x * 2; }

/*@ requires 0 <= a && a <= 100 && 0 <= b && b <= 100;
    ensures \result >= a && \result >= b && \result <= 100; */
int max(int a, int b) {
  if (a > b) return a;
  return b;
}

int main(void) { return twice(3) + max(1, 2); }
```
```
$ .lake/build/bin/diva c prove --check -o prove.lean test/c/contracts/contracts.c
[diva] running Lean on prove.lean
wrote prove.lean
checked by Lean: the functions meet their contracts, and the top-level expressions don't fail
```
`prove` also proves that no `int` operation overflows: `x * 2` because `requires` bounds
`x`, and the sum in `main` because the `ensures` bound the results.

A loop usually needs a `loop invariant` just before it, as in
[invariants.c](test/c/invariants/invariants.c):
```c
/*@ requires 0 <= n && n <= 1000;
    ensures \result == 2 * n; */
int twice(int n) {
  int s = 0;
  /*@ loop invariant 0 <= i && i <= n;
      loop invariant s == 2 * i; */
  for (int i = 0; i < n; i++) {
    s = s + 2;
  }
  return s;
}
```
`prove` proves that the invariant holds when the loop starts, and after each iteration.
When the loop ends, the invariant and the negated condition must give the `ensures` of
the function. In the loop, `prove` also knows the `requires` about the locals that the
loop doesn't change.

A call that breaks a `requires` is reported at the call, with the clause it may break and
the values of the parameters. In Rust, contracts are attributes, as in
[bad_call.rs](test/rust/bad_call/bad_call.rs):
```rust
use diva_contracts::{ensures, requires};

#[requires(0 <= x && x <= 1000)]
#[ensures(|r| r == 2 * x)]
fn twice(x: i32) -> i32 {
    x * 2
}

fn main() {
    twice(2000);
}
```
```
$ .lake/build/bin/diva rust analyze test/rust/bad_call/bad_call.rs
test/rust/bad_call/bad_call.rs:14:5-15: `twice(2000)`: may break `0 <= x && x <= 1000` at test/rust/bad_call/bad_call.rs:7:12-30 (x: 2000)
   14 |     twice(2000);
      |     ^^^^^^^^^^^
```
When Lean rejects the proofs of `prove`, these messages are printed before Lean's errors.

When Lean can't prove that a function meets its contract, `prove` checks each `ensures`
alone, and names the ones that Lean can't prove. As in
[wrong_contract.ml](test/cli/wrong_contract/wrong_contract.ml), where `sum 0` is `0`:
```ocaml
let rec sum n = if n <= 0 then 0 else n + sum (n - 1)
(*@ r = sum n
    requires n >= 0
    ensures r > 0 *)

;; sum 10
```
```
wrong_contract.ml:5:5-17: `sum` may not meet `ensures r > 0`
    5 |     ensures r > 0 *)
      |     ^^^^^^^^^^^^^
```
If the body may fail, or break a `requires` or a loop invariant, `prove` says so instead.

### With an Oracle

`spec` and `synth` ask an oracle for the missing parts of a program (contracts or the
code/body of functions). The oracle is provided through the command `--oracle CMD`
(such as an LLM's command-line tool). DIVA puts them in the program, and Lean checks that every
contract holds. DIVA then writes the changed files in place, or to `-o FILE`. The rest of
the program stays as it was. The examples below use the oracles of the tests, scripts that give fixed
answers.

`synth` writes the code of the functions whose body is a stub, `{ assert(0); }` in C,
`todo!()` in Rust and `panic(...)` in Go, as `max` in [synth.c](test/c/synth/synth.c):
```c
/*@ ensures \result >= a && \result >= b && (\result == a || \result == b); */
int max(int a, int b) { assert(0); }
```
DIVA sends clang's and Lean's errors back to the oracle, until an answer is accepted:
```
$ .lake/build/bin/diva c synth --quiet --oracle test/c/synth/llm.sh -o max.c test/c/synth/synth.c
round 1: the oracle proposes
  max: { return a }
rejected: DIVA can't read the program
round 2: the oracle proposes
  max: { return a; }
rejected by Lean
  `max` may not meet its contract
round 3: the oracle proposes
  max: { if (a > b) return a; return b; }
accepted

wrote max.c
```
In `max.c`, the body of `max` is now `{ if (a > b) return a; return b; }`.

With an LLM as the oracle, such as Claude (`claude -p` reads the question on
its standard input):
```
$ .lake/build/bin/diva c synth --oracle "claude -p" -o max.c test/c/synth/synth.c
[diva] asking the oracle `claude -p` (question 1)
[diva] running Lean on /tmp/tmp.XXXXXXXX/prove.lean
round 1: the oracle proposes
  max: { if (a >= b) return a; return b; }
accepted

wrote max.c
```
In `max.c`:
```c
/*@ ensures \result >= a && \result >= b && (\result == a || \result == b); */
int max(int a, int b) { if (a >= b) return a; return b; }
```

`spec` writes the contracts that `prove` needs. In [spec.ml](test/ocaml/spec/spec.ml),
`quad` has a contract, but `double`, which it calls, has none:
```ocaml
let double x = x + x

let quad x = double (double x)
(*@ r = quad x
    requires 0 <= x && x <= 1000
    ensures r >= 0 *)
```
```
$ .lake/build/bin/diva ocaml spec --quiet --oracle test/ocaml/spec/llm.sh -o spec.ml test/ocaml/spec/spec.ml
round 1: the oracle proposes
  double: (*@ r = double x
    ensures r = x + x *)
rejected `double`: Lean can't prove that the function meets it
round 2: the oracle proposes
  double: (*@ r = double x
    requires 0 <= x && x <= 2000
    ensures r = x + x *)
accepted: `double`

1 of 1 functions have a proved contract: `double`.
Lean proves the whole program.

wrote spec.ml
```
`spec` asks for all the missing contracts and Lean checks each contract on its own.
DIVA keeps each one that Lean proves, and asks again for the others. Then Lean checks
the whole program. Here the first contract is rejected because `x + x` may overflow
without a bound on `x`. The accepted contract is written after `double`, in `spec.ml`.

With Claude Code:
```
$ .lake/build/bin/diva ocaml spec --oracle "claude -p" -o spec.ml test/ocaml/spec/spec.ml
[diva] asking the oracle `claude -p` (question 1)
[diva] running Lean on /tmp/tmp.XXXXXXXX/prove.lean
[diva] running Lean on /tmp/tmp.XXXXXXXX/prove.lean
round 1: the oracle proposes
  double: (*@ r = double x
    requires 0 <= x && x <= 2000
    ensures r = x + x *)
accepted: `double`

1 of 1 functions have a proved contract: `double`.
Lean proves the whole program.

wrote spec.ml
```
In `spec.ml`:
```ocaml
let double x = x + x
(*@ r = double x
    requires 0 <= x && x <= 2000
    ensures r = x + x *)

let quad x = double (double x)
(*@ r = quad x
    requires 0 <= x && x <= 1000
    ensures r >= 0 *)
```

`verify` runs `synth` and `spec` with the oracle, then `analyze` and `prove`, and prints a
summary. In [verify.ml](test/ocaml/verify/verify.ml), `close` has a contract but no code.
It calls `dist`, which calls `abs`, which has no contract:
```ocaml
let abs x = if x < 0 then -x else x

let dist a b = abs (a - b)
(*@ r = dist a b
    requires -1000 <= a && a <= 1000 && -1000 <= b && b <= 1000
    ensures r >= 0 && (r = a - b || r = b - a) *)

(* whether `a` and `b` are at most `d` apart, by `dist` *)
let close a b d = assert false
(*@ r = close a b d
    requires -1000 <= a && a <= 1000 && -1000 <= b && b <= 1000
    ensures r = (a - b <= d && b - a <= d) *)
```
```
$ .lake/build/bin/diva ocaml verify --oracle "claude -p" -o verify.ml test/ocaml/verify/verify.ml
[diva] asking the oracle `claude -p` (question 1)
[diva] running Lean on /tmp/tmp.XXXXXXXX/prove.lean
round 1: the oracle proposes
  close: dist a b <= d
accepted

wrote verify.ml
[diva] asking the oracle `claude -p` (question 2)
[diva] running Lean on /tmp/tmp.XXXXXXXX/prove.lean
round 1: the oracle proposes
  abs: (*@ r = abs x
    requires -2000 <= x && x <= 2000
    ensures r >= 0 && (r = x || r = -x) *)
accepted

wrote verify.ml
no runtime error is possible
[diva] running Lean on /tmp/tmp.XXXXXXXX/prove.lean

summary:
  the oracle wrote the code of `close`, and Lean proved it
  the oracle wrote the contracts of `abs`, and Lean proved them
  no runtime error is possible
  Lean proved that the functions meet their contracts
```
In `verify.ml`:
```ocaml
let abs x = if x < 0 then -x else x
(*@ r = abs x
    requires -2000 <= x && x <= 2000
    ensures r >= 0 && (r = x || r = -x) *)

let dist a b = abs (a - b)
(*@ r = dist a b
    requires -1000 <= a && a <= 1000 && -1000 <= b && b <= 1000
    ensures r >= 0 && (r = a - b || r = b - a) *)

(* whether `a` and `b` are at most `d` apart, by `dist` *)
let close a b d = dist a b <= d
(*@ r = close a b d
    requires -1000 <= a && a <= 1000 && -1000 <= b && b <= 1000
    ensures r = (a - b <= d && b - a <= d) *)
```

## Projects

A C, OCaml or Go program may have several files. List them, in any order:
```bash
diva c analyze main.c lib.c
diva ocaml analyze main.ml lib.ml
diva go analyze main.go lib.go
```
Or give the folder of the project's build description, and DIVA finds the files:

- C: the folder of the compilation database, `compile_commands.json`. It lists the
  `.c` files and the flags of each one (`-I`, `-D`, ...). CMake writes it, and
  [Bear](https://github.com/rizsotto/Bear) writes it for any build, such as `make`:
  ```bash
  cmake -B build -DCMAKE_EXPORT_COMPILE_COMMANDS=ON   # or: bear -- make
  diva c analyze build
  ```
- OCaml: the folder of the `dune` file of an executable. dune gives its modules,
  and the libraries of the project that it uses (`Mylib.Calc`). Libraries from opam aren't
  supported.
  ```bash
  diva ocaml analyze bin
  ```
- Rust: the folder of the `Cargo.toml` of the crate, or its root file. The `mod` items
  give its modules.
  ```bash
  diva rust analyze .
  ```
- Go: the folder of the `go.mod` of a module. DIVA reads its package `main`, and the
  packages of the module that it imports.
  ```bash
  diva go analyze .
  ```

In OCaml, the contract of a function can also be in the `.mli` file, just after its `val`.
DIVA reads the `.mli` file of each `.ml` file. It doesn't check the `.ml` file against the
`.mli` file yet.
```ocaml
val inc : int -> int
(*@ r = inc x
    requires 0 <= x && x < 100
    ensures r = x + 1 *)
```
In C, the contract of a function can also be in a header, just before its prototype. DIVA
reads the header `x.h` of each file `x.c`.
```c
/*@ requires 0 <= x && x < 100;
    ensures \result == x + 1; */
int inc(int x);
```

## Commands

| command | does |
|---|---|
| `diva run FILE` | evaluate the program and print its value |
| `diva print FILE` | print the program as DIVA reads it |
| `diva analyze FILE` | prove that the program can't fail, or say where it may |
| `diva hints FILE` | print the hints the analysis infers: the values of parameters and results |
| `diva opt FILE` | print the program optimised with what the analysis proved (`--cert`: a Lean file stating that both are equivalent) |
| `diva cert FILE` | write a Lean file stating that the program can't fail (`--check` runs Lean on it) |
| `diva prove FILE` | write a Lean file proving that the functions meet their contracts |
| `diva equiv --fn f A B` | prove that `f` gives the same results in `A` and `B`, such as a C function and its Rust port: the same `requires`, no failure, equal results. `f` can't be recursive yet. If both bodies end with a loop, `--invariant` relates the two loops (`s = s'`: a primed name is one of `B`). |
| `diva c port --fn f --oracle CMD FILE.c` | an oracle writes the Rust version of the C function `f`, and Lean checks it as `equiv` does. If Lean rejects it, DIVA asks again with Lean's errors. DIVA writes the Rust file (`f.rs`, or `-o`) only if Lean accepts it |
| `diva spec --oracle CMD FILE` | an oracle writes the missing contracts and loop invariants, Lean checks them, and DIVA writes them in `FILE` |
| `diva synth --oracle CMD FILE` | for each function with a contract and the body `assert false`, an oracle writes a body, Lean checks that it meets the contract, and DIVA writes it in `FILE` |
| `diva verify FILE` | run `analyze`, then `prove` if a function has a contract, then print a summary. With `--oracle`, run `synth` and `spec` first. With `--infer`, run `prove --infer` |
| `diva ocaml CMD FILE.ml ...` | the same commands on an OCaml program, read by the OCaml frontend. A program may have several files (see [Projects](#projects)). An overflow is a failure, though OCaml wraps around, unless `--wrap` makes it wrap around |
| `diva c CMD FILE.c ...` | the same commands on a C program, read by clang and the C frontend. A program may have several `.c` files (see [Projects](#projects)): clang reads each one, and `extern` names a global variable of another file. A signed overflow is a failure. `unsigned` overflows and conversions wrap around, as in C, unless `--unsigned-overflow-check` or `--conversion-check` makes them failures |
| `diva rust CMD FILE.rs` | the same commands on a Rust crate, given by its root file or its `Cargo.toml`, read by the Rust frontend. Contracts and loop invariants come from [diva-contracts](frontend/rust/diva-contracts). A cast with `as` wraps around, as in Rust, unless `--conversion-check` makes it a failure |
| `diva go CMD FILE.go ...` | `run`, `print`, `analyze`, `opt`, `hints`, `cert`, `prove`, `spec`, `synth` and `verify` on the files of a Go package `main`, or on a module, given by its folder or its `go.mod` (see [frontend/go](frontend/go)): integer and `bool` functions, with `if`, `switch`, `for`, `break`, `continue`, labels, recursion and global variables. Contracts ([contract.go](frontend/go/contract.go)): `//@ requires e` and `//@ ensures e` (`result`, or its name, is the result) before a function, `//@ invariant e` before a `for`. A stub (for `synth`) is a body that is only `panic(...)`. Overflows fail unless `--wrap` |

Options of `analyze`:
- `--entry f,g`: also analyze `f` and `g` for all the arguments of their types, as functions
  of a library. Ref and array arguments are new, not the program's own. The call assumes
  the `requires` and what the types say, such as `0 <= offset` for a Go slice;
- `--oracle CMD`: ask a command (such as an LLM), for hints when the analysis finds a possible failure;
- `--fuel N`: how deep a run may go (also for `run`). `analyze` runs the calls whose
  arguments are literals, such as `count [1; 2; 3]`, and uses their results.

`--oracle CMD` runs the shell command `CMD` (such as an LLM) with a question on its standard
input, and reads the answer from its standard output (as a json object the format of which is
described in the question).
DIVA checks the answer, and if it is rejected, asks again with the reason at most `--rounds N`
times (3 by default).
`--timeout S` ensures that the call to `CMD` does not take longer than `S` seconds.

## How it works

The commands are in [Commands.lean](Diva/Cli/Commands.lean).

- **Core language** ([Ast.lean](Diva/Core/Ast.lean), [Semantics.lean](Diva/Core/Semantics.lean)):
  an untyped ML with integers, booleans, lists, closures, arrays, refs, constructors
  and exceptions, and a big-step semantics `Eval`.
- **Frontends:** the parser of DIVA's native language ([Parser.lean](Diva/Frontend/Parser.lean)),
  an OCaml frontend ([frontend/ocaml](frontend/ocaml)) that type-checks the file with
  the OCaml compiler and prints the core program as S-expressions (library functions are
  written in OCaml in [prelude.ml](frontend/ocaml/prelude.ml)), and a C frontend
  ([C.lean](Diva/Frontend/C.lean)) that reads the typed tree of clang (`-ast-dump=json`),
  a Rust frontend ([frontend/rust](frontend/rust)) that reads the crate with `syn`, and a
  Go frontend ([frontend/go](frontend/go)) that type-checks the file with `go/types`. The
  Rust and Go frontends print S-expressions too ([doc/sexp.md](doc/sexp.md)).
  In C, each `int` operation checks that its result fits in 32 bits, locals and loops
  are translated in continuation-passing style, and contracts are read by
  [Acsl.lean](Diva/Frontend/Acsl.lean). It supports functions on integers, with `if`, loops,
  calls, recursion, global variables, arrays (also as parameters: `int a[]`, `int *a`),
  structs and typedefs: no other pointers yet.
- **Abstract interpretation** ([AbsInt/](Diva/AbsInt)): an untrusted inference finds
  hints (intervals, kinds of values, function summaries). A checker, proved sound,
  checks them in one pass (`mayFail_sound`). Arrays, refs, exceptions and the parts of
  lists and ADT values are analyzed too, but that part isn't proved yet.
- **Deductive verification** ([Vc.lean](Diva/Verify/Vc.lean), [Prove.lean](Diva/Verify/Prove.lean)):
  each function with a contract gets a formula, its verification condition. Its proof
  shows that the function, called on arguments that satisfy its `requires`, gives a result
  that satisfies its `ensures`. The formula is proved sound against a weakest-precondition
  calculus ([Wp.lean](Diva/Verify/Wp.lean)).
- **Optimiser** ([Opt.lean](Diva/Verify/Opt.lean)): the program is rewritten with what the
  analysis proved about its values: constants are folded, dead branches and proved
  `assert`s are removed. The result is proved equivalent to the program
  (`optimize_correct`).
- **Oracles**, such as LLMs, are (ironically) untrusted: their hints, contracts and proofs are checked.

### What is trusted

Each module's title says which of these it is:
- **trusted**: assumed correct. A bug there can make DIVA claim something false.
- **proved**: proved correct against the semantics, in Lean.
- **untrusted**: its output is checked, by Lean or by a proved checker. A bug there
  makes a check fail, or a message wrong, but can't make DIVA claim something false.

A result of DIVA is correct if the trusted parts are correct:
- the Lean kernel, which checks every proof;
- the semantics of the core language ([Ast.lean](Diva/Core/Ast.lean),
  [Semantics.lean](Diva/Core/Semantics.lean)), and the definitions used in the statements
  of the theorems, such as `HoareTriple` and the reads of arrays in contracts
  (`Store.alen`, `Store.elem`, `Store.elemsIn`, `Store.frame`) ([Hoare.lean](Diva/Verify/Hoare.lean));
- the frontends, which translate OCaml, C, Rust, Go and their contracts (Gospel, ACSL,
  `diva-contracts`, `//@` comments) into the core language ([frontend/](frontend),
  [Diva/Frontend/](Diva/Frontend));
- [Load.lean](Diva/Cli/Load.lean), which chooses the files of the program and runs the
  frontend on them;
- the messages that say a result is proved
  ([Report.lean](Diva/Cli/Report.lean), [Main.lean](Main.lean));
- the printing of the program and of its contracts into Lean
  ([Cert.lean](Diva/Verify/Cert.lean), [Prove.lean](Diva/Verify/Prove.lean)): the
  theorems are about the printed program;
- [Equiv.lean](Diva/Transform/Equiv.lean), which builds the function that `equiv` proves:
  it compares the two bodies, and runs two loops side by side;
- [Entries.lean](Diva/Transform/Entries.lean), which makes `analyze --entry f` analyze `f` on
  every argument that satisfies its `requires`;
- [CheckFile.lean](Diva/Verify/CheckFile.lean), which runs Lean on a file inside `diva`
  and rejects `sorry`.

The main theorems are in [Proved.lean](Diva/Proved.lean). `#print axioms` shows that they
use only Lean's standard axioms. DIVA rejects a Lean file that uses `sorry` or
`native_decide`.

Two caveats:
- `analyze` and `opt` run the analysis as a compiled program, so they also trust the Lean
  compiler. `cert --check`, `opt --cert --check` and `prove --check` don't: the kernel
  checks their results.
- The analysis of arrays, refs and exceptions (`aevalExt`) is **unproved**: `analyze` uses
  it, and says so when its answer depends on it.

## Tests

```bash
make test   # unit tests (#guard), then the programs of test/ and the diff tests
make test -j4    # 4 tests at a time
make test-update -j4  # the same, and rewrite the expected outputs
```

## TODO

- C: pointers (other than array parameters), global structs.
- `prove` for the bit operations (`&`, `|`, `^`, shifts): `omega` doesn't handle them.
- `prove` and arrays:
  - global arrays.
  - in a function that writes arrays, a loop forgets what `requires` says about their
    elements: its invariant must say it again.
  - after a Rust call that writes an array, only its length and `ensures` are known (no
    quantifiers). Go and C calls forget all arrays.
  - contracts: C and Go can't read arrays, Rust reads only integer elements. C has no
    `\old` or `assigns`.
- `analyze`: unions of intervals from the join of two branches (`x < 0 || x > 10`), and
  relations between variables (`a != b ==> a - b != 0`).
- `analyze`: say that an `assert` always fails, instead of may fail, once the analysis
  behind its messages is proved.
- Messages: underline the condition of an `assert` (`x != 0` in `assert(x != 0)`), not
  the name `assert`.
- Messages: when the problem is with a function, underline its name or its whole line,
  not only the first character of the line.
- OCaml: `=` on arrays and on values of a type variable, `compare` and `<` on
  structures, strings, checking a `.ml` file against its `.mli` file.
- OCaml: nested modules (`module M = struct ... end`), and libraries from opam.
- Rust: storing the result of a `checked_*` method in a variable (today it must be used
  right away, as in `a.checked_add(b).unwrap()`).
- Rust: `while let`, `==` on enums and tuples, traits, `&mut` other than on arrays, slices
  and `Vec`s, `push` on a `&mut Vec<T>` parameter, `v[i].push(x)`, the other methods of
  arrays, slices and `Vec`s, `iter()` outside a `for`, and the Unicode methods of `char`,
  such as `c.is_alphabetic()`.
- `analyze` on `Vec`s: a `push` that grows the array, when the length isn't known, and the
  length of a `Vec` against the length of its array, give false alarms. So does `--entry`
  on slices and `Vec`s: the call assumes that they are in their array, but the analysis
  doesn't relate the fields of a record to each other or to the length of the array.
- Missing proofs (the analysis of refs, exceptions, arrays and ADT values).
- Add an MCP
- Use one session/instance of an "oracle" for a whole run
- Weak contracts (mutation testing): if Lean still proves a contract after a small change
  of the code (`+` to `-`), the contract says too little.
- `diva repair`: when Lean can't prove a contract because the code is wrong, the oracle
  proposes a fix of the code. DIVA keeps it only if Lean then proves the contract.
- Use `lean-fmt` (and/or other tools) to format source code
- Records (structs, objects) in the core language.
- `prove`: a type for records, so that it can prove that reading a field of a record
  parameter doesn't fail, and fields in contracts (`r.x`).
- `diva equiv`: recursive functions, loops that aren't in lockstep or that use memory,
  calls of functions without a contract in the two bodies, and whole programs.
- `diva equiv`: find the invariant of the two loops instead of `--invariant`. Keep the loop
  invariants of each source, add the equalities between locals of the same type, and drop
  those that Lean can't prove. Else ask the oracle.
- `diva equiv`/`port`: whole files and projects.
- `port`: other pairs of languages.
- `port`: porting of spec/contracts.
- Go: `append(s, t...)`, `copy`, pointers, methods and strings. A slice built by
  `append` in a loop: `analyze` reports reads past its array, as it has no relations
  between variables (the length of the slice and that of its array).
- New frontends: Python (dicts, objects), C++ (records, from
  the C frontend), TypeScript (records, floats), Ada (records, from libadalang's AST).
- Verify/Analyze programs using multiple languages.

## License

Apache License 2.0, see [LICENSE](LICENSE) and [NOTICE](NOTICE).
