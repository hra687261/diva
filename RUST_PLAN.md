# Plan: Rust in DIVA

> The current plan is in [agents/plan.md](agents/plan.md). It says what is done or out of date here.

This plan explains how DIVA can support Rust: run Rust programs, find their runtime
errors (`check`), prove their contracts with Lean (`prove`), and let an oracle write
contracts and code (`spec`, `synth`). It starts with a small subset, as C and OCaml did,
and grows to the safe Rust that algorithmic code uses.

## 1. Scope

"Full support" means the safe Rust of ordinary programs and libraries:
- integers of every width, `bool`, `char`, `()`, tuples, arrays, slices, `Vec`,
  `String` and `&str`;
- `struct`, `enum`, `match`, `if let`, `while let`, `Option`, `Result` and `?`;
- functions, methods (`impl`), closures, generic functions, traits with static dispatch,
  and `#[derive]` of the standard traits;
- loops (`while`, `loop`, `for` over ranges and iterators), `break` with a value,
  labels, `continue`;
- shared references `&T` and mutable references `&mut T`, `Box<T>`;
- modules, `use`, and the crates of a Cargo workspace.

Out of scope: `unsafe`, raw pointers, FFI, threads and `async`, `dyn Trait`,
`Rc`/`RefCell`/`Cell`, inline assembly, and crates from crates.io other than the
standard library. These may come later, but they aren't needed by most of the code that
DIVA targets.

## 2. Principles

- **Mainstream tools only.** rustc and Cargo check the program. The
  [syn](https://docs.rs/syn) crate parses it. No nightly toolchain, and no research
  frontend.
- **rustc checks first.** DIVA reads only a program that `cargo check` (or `rustc` for
  one file) accepts. So the frontend can assume the program is well typed and that the
  borrow checker accepts it. This matters for references (section 6).
- **The frontend is untrusted**, as for C and OCaml. A bug in it can make DIVA prove a
  different program. The Lean kernel checks the proofs about the program that the
  frontend gives.
- **Same output as the OCaml frontend.** The Rust frontend writes the S-expressions that
  `Sexp.items` reads. Most of the Lean side is then already there.
- **Small steps.** Each milestone (section 12) is usable and tested on its own.

## 3. Contracts

A contract is a set of attributes on a function. They come from a small crate,
`diva-contracts`, whose attributes do nothing: they only let rustc accept the code.
Prusti (`prusti-contracts`) and Creusot (`creusot-contracts`) do the same. The shape is
the one of rustc's experimental `core::contracts`, so that moving to it later is easy.

```rust
use diva_contracts::{ensures, invariant, requires};

#[requires(0 <= x && x < 100)]
#[ensures(|r| r == x + 1)]
fn inc(x: i32) -> i32 {
    x + 1
}

#[requires(n >= 0)]
#[ensures(|r| r == n)]
fn count(n: i32) -> i32 {
    let mut i = 0;
    while i < n {
        invariant!(0 <= i && i <= n);
        i += 1;
    }
    i
}
```

### First version

- `#[requires(e)]`: `e` holds when the function is called. Several `requires` mean all of
  them hold.
- `#[ensures(|r| e)]`: `e` holds for the result `r`. The closure names the result. A
  function that gives `()` writes `|_|`.
- `invariant!(e);`: a loop invariant, the first statement of the body of a `while`, a
  `loop` or a `for`. It is a macro, not an attribute: stable rustc doesn't accept
  attributes on statements.
- `e` is a Rust expression made of: integer and boolean literals, the parameters, the
  result, `+ - * / %`, the comparisons, `&& || !`, and parentheses.
- In a contract, arithmetic is on mathematical integers: `x + 1` can't overflow. The type
  of each parameter and of the result adds its range, as in DIVA's contracts for C.

### Later

- `a.len()` and `a[i]` on arrays, slices and `Vec`.
- Quantifiers, written as closures: `forall(|i: usize| i < a.len() ==> a[i] >= 0)`.
  `==>` isn't Rust syntax: `implies(p, q)` is the form that rustc accepts.
- `old(e)`: the value of `e` when the function is called. It is needed for `&mut`
  parameters: `#[ensures(|_| *x == old(*x) + 1)]`.
- Calls of functions marked `#[pure]` in contracts, as Prusti does. A pure function has
  no side effect and always terminates. Lean checks both.
- `#[decreases(e)]` for the termination of recursive functions and loops, if DIVA proves
  termination one day.

## 4. Architecture

```
Cargo.toml / file.rs
   | cargo check (or rustc with diva-contracts)      rejects ill-typed programs
   v
frontend/rust (syn)                                  untrusted
   - reads the files of the crate, and resolves `mod` and `use`
   - finds the types (section 5)
   - translates to DIVA's core language
   - writes S-expressions (as frontend/ocaml)
   v
Sexp.lean -> Resolve.lean -> core program            existing Lean code
   v
run / check / prove / spec / synth                   existing commands
```

On the Lean side:
- `Lang.rust`, and `diva rust CMD`, as `diva ocaml CMD`;
- a reader in `Main.lean`, as `ocamlReader`, that runs `frontend/rust`;
- `rustFiles`, as `ocamlFiles`: the files of the crate, from `cargo metadata`;
- the parts of `Sexp.lean` for what the OCaml frontend doesn't write yet: contracts given
  as terms (section 9), and the new kinds of values (sections 6 and 7).

The frontend is a Cargo project in `frontend/rust/`, built by `frontend/rust/build.sh`
next to `ocaml-frontend`. Its dependencies are `syn` (with the features `full`,
`visit` and `extra-traits`), `proc-macro2` (with `span-locations`, for the positions),
and `quote`. `Cargo.lock` is committed, so that the build is the same everywhere. The Nix
flake gets `cargo` and `rustc` (stable).

## 5. Types

`syn` gives no types, but the frontend needs them:
- the width and the sign of each integer operation, for the overflow checks;
- which method a call `x.f()` names: the `impl` of the type of `x`;
- whether a value is copied or moved (`Copy` types);
- the trait `impl` that a generic call uses.

The frontend infers them itself. rustc already checked the program, so the frontend
only has to find the types that rustc found:
- the signatures of functions, methods, struct fields and enum variants give their
  types;
- local inference, by unification, over the body of each function: `let` with or without
  a type, operators, calls, method calls, field accesses, `match` arms;
- an integer literal with no other type is an `i32`, and a float is out of scope, as in
  rustc;
- if the frontend can't find a type, it stops with a message that asks for an annotation
  (`let x: u8 = ...`). It never guesses.

If this inference becomes too large, the next mainstream option is rust-analyzer's
libraries (`ra_ap_hir`). They give full types on stable Rust, but their API changes
often. rustc's own outputs (`-Zunpretty=thir-tree`, Stable MIR) need nightly.

## 6. From Rust to DIVA's core language

DIVA's core language has integers, booleans, `()`, closures, `let`, `let rec`, `if`,
lists, arrays, refs, constructors (`C v`), `match` on a constructor, `assert`,
exceptions, and the arithmetic operators. The OCaml and C frontends already translate
tuples, records, loops and mutable locals into it. Rust is translated the same way.

| Rust | DIVA |
|---|---|
| `i8` ... `i128`, `u8` ... `u128`, `isize`, `usize` | integers, with the machine type of each operation (as `int` in C) |
| `a + b` on `i32` | the operation, then an `assert` that the result is in the range of `i32` |
| `/` and `%` | division by zero is a runtime error, and so is `i32::MIN / -1` |
| `as` casts | functions of the prelude (section 7): truncation, sign extension |
| `wrapping_*`, `checked_*`, `saturating_*` | functions of the prelude |
| `bool`, `()`, `char` | booleans, `()`, integers (the code of the character) |
| `let`, shadowing, blocks as expressions | `let`, nested `let` |
| `let mut x` | a ref, or a parameter of a loop function (as the locals of C) |
| `if`, `if let`, `match`, `while let` | `if`, constructor tests, the pattern compiler of the OCaml frontend |
| functions, recursion | `let`, `let rec` |
| mutual recursion | a group of `let rec` (needs a change of the core language, also wanted for OCaml and C) |
| `while`, `loop`, `break v`, `continue`, labels | loop functions `%loop`, as in C |
| `for i in a..b` | a `while` loop on a counter |
| `for x in v.iter()` | a `while` loop on an index, for arrays, slices and `Vec` |
| tuples, `struct`, tuple structs | tuples, as the records of OCaml |
| `s.f = v` on a `let mut s` | the tuple built again with the new field |
| `enum`, `Option`, `Result` | constructors |
| `?` | a `match` that returns the `Err` or `None` |
| `panic!`, `assert!`, `unreachable!`, `unwrap()` on `None`, `expect` | runtime errors (`assert false`) |
| `[T; N]`, slices | DIVA arrays (`alloc`, `get`, `set`, `len`), with bounds checks |
| `Vec<T>` | a ref to a pair (array, length), managed by the prelude (section 7) |
| `String`, `&str` | a `Vec` of `u8`, through the prelude. Needs only what `Vec` needs |
| closures | DIVA closures. A closure that changes a captured variable captures its ref |
| `impl` methods | functions named `Type::method`, whose first parameter is `self` |
| generic functions | one DIVA function: the core language is untyped. A call of a trait method in it is resolved for each type it is used with (monomorphisation in the frontend) |
| traits, `#[derive]` | functions written by the frontend for `Clone`, `Copy`, `PartialEq`, `Eq`, `PartialOrd`, `Ord`, `Default`, `Debug` |
| `Box<T>` | the value itself: a `Box` has one owner |
| `const`, `static` (not `mut`) | top-level `let`s |
| `mod`, `use`, `pub` | names such as `a::b::f`, resolved by the frontend |

### References

Most of the work on Rust is here. The borrow checker helps: rustc has already proved that
a `&mut` has no alias while it is used, and that what a `&T` points to doesn't change
while it is used.

1. **`&T`, shared references.** What a `&T` points to can't change while the reference
   lives. So `&x` is translated as the value of `x`, and `*r` as `r`. This is exact for
   types without interior mutability, which are the only ones in scope.
2. **`&mut x`, where `x` is a local.** `x` becomes a DIVA ref. `&mut x` gives the ref, and
   `*r` reads or writes it. A function with a `&mut` parameter gets the ref. The
   semantics is exact.
   - For `prove`, the contract of such a function speaks of the value before the call,
     `old(*x)`, and after it, `*x`. `prove` already handles global variables in the store
     before and after a call. A `&mut` parameter is handled the same way.
   - Two `&mut` parameters never point to the same place: rustc proved it. DIVA's proof
     needs this fact. A caller passes refs to different locals, so the proof is direct
     at the call. The contract of the function gets the fact as a `requires`.
3. **`&mut v[i]`, `&mut s.f`, `iter_mut()`.** These point inside an array or a struct.
   The core language has no such pointer. Two options:
   - add a value "a slot of an array" (an address and an index) to the core language,
     with `deref` and `assign` on it. This changes the semantics and the proofs of the
     core language (`Semantics.lean`, `Wp.lean`, the abstract interpreter);
   - translate a function that takes `&mut s.f` as one that takes the value and gives
     back the new value (the "backward function" of Aeneas), and write it back at the
     call. This keeps the core language, but is only possible where the frontend sees
     what is borrowed.

   Start with the second option for the simple cases (a field or an element passed to a
   call), and reject the others. Move to the first one if real code needs it.

Without these three steps, DIVA would only take Rust code without references, and that
is rare.

## 7. The Rust prelude

The OCaml frontend reads `prelude.ml`: OCaml's standard functions written in the subset
that DIVA supports. Rust gets `prelude.rs`, translated by the same frontend:
- the casts and the `wrapping_*`, `checked_*` and `saturating_*` operations;
- `Vec`: `new`, `with_capacity`, `push`, `pop`, `len`, `is_empty`, indexing, `swap`,
  `iter`, `contains`, `clear`. `push` grows the array when it is full, as Rust's `Vec`
  does;
- `Option` and `Result`: `unwrap`, `expect`, `unwrap_or`, `map`, `and_then`, `ok_or`,
  `is_some`, ...;
- `min`, `max`, `abs`, `pow`, `swap`;
- iterators, in a later milestone: `map`, `filter`, `sum`, `count`, `enumerate`, `zip`,
  `rev`, `fold`, `any`, `all`, `collect` into a `Vec`. A chain of iterators is translated
  into one loop when the frontend sees the whole chain. Otherwise it is rejected.

Only the functions of the prelude that the program uses are kept, as for OCaml.

## 8. Positions and errors

`proc-macro2` with `span-locations` gives the line and the column of each token. The
frontend turns them into byte offsets of the file, and then of the program
(`SourceMap`), as the OCaml frontend does. So every message of `check` and `prove`
points to the Rust source, such as `src/lib.rs:12:5-12:10`.

Errors of the frontend name what isn't supported, at its place: "DIVA doesn't support
`dyn Trait` yet".

## 9. Contracts in the frontend

The frontend reads the attributes `requires` and `ensures` and the macro `invariant!`
with `syn`, as Rust expressions. It translates them into terms itself, with the span of
each clause, instead of giving text to Lean as the OCaml frontend does. So `Sexp.lean`
gets a form for a contract given as terms. It checks that a contract uses only the
parameters, the result and the constants, as `Resolve.lean` does now.

A contract in a trait (`trait Stack { #[ensures(...)] fn push(...); }`) applies to every
`impl` of the method. This is like a contract in a C header or an OCaml `.mli`.

## 10. Projects

- One file: `diva rust check file.rs`.
- A crate or a workspace: `diva rust check .` or `diva rust check path/to/Cargo.toml`.
  DIVA runs `cargo metadata` to find the crate, its root file (`src/main.rs` or
  `src/lib.rs`) and the files of its modules (`mod a;` is `a.rs` or `a/mod.rs`).
- The entry points are `main`, or for a library, the `pub` functions (as `--entry`).
- Only the files that the program needs are read, as in C and OCaml.
- `#[cfg(test)]` modules and `#[test]` functions are skipped. Later, a `#[test]` can be a
  program for `check`.
- `diva-contracts` is the only dependency allowed besides `std`. Another dependency is an
  error, as opam libraries are for OCaml.

## 11. The oracle

- The question to the oracle describes the Rust subset and the contract attributes, with
  an example (`ContractOracle.intro` and `contractExample`).
- A contract goes just before its function, as in C (`contractEdits`).
- A stub for `synth` is a function whose body is `todo!()` or `unimplemented!()`.
- The answers are checked as for C and OCaml: the code must not change, and Lean proves
  each contract.

## 12. Milestones

Each milestone ends with tests, an updated README, and a commit.

| | Milestone | Done when |
|---|---|---|
| M0 | `syn` works in the build: `frontend/rust` prints the functions of a file, their attributes and their positions. Nix gets `cargo` and `rustc` | `frontend/rust/build.sh` builds it |
| M1 | `diva-contracts`: the attributes and `invariant!` | rustc accepts a file that uses them |
| M2 | `diva rust run` on integers, `bool`, `()`, `let`, `let mut`, `if`, arithmetic, calls, recursion, `return` | `test/rust/` and a script that compares DIVA with the rustc debug build agree |
| M3 | `check`: overflow, division by zero, `panic!`, `assert!`, `unreachable!` | the tests of overflows and panics |
| M4 | contracts and `prove` | the Rust versions of the OCaml and C contract tests |
| M5 | loops: `while`, `loop`, `for` on ranges, `break`, `continue`, `invariant!` | the C loop tests, in Rust |
| M6 | crates: `cargo metadata`, modules, `use`, `pub`, entry points | a test crate with 3 modules |
| M7 | `spec` and `synth` for Rust | the oracle tests, in Rust |
| M8 | tuples, structs, enums, `match`, `Option`, `Result`, `?` | tests of each |
| M9 | arrays, slices, `Vec`, `String` (prelude), and `a.len()`, `a[i]` in contracts | tests of each, and the array tests of C |
| M10 | `&T`, and `&mut` to locals (section 6, steps 1 and 2), with `old` | tests with `swap`, counters, accumulators |
| M11 | methods, `impl`, generics, traits with static dispatch, `#[derive]` | a generic stack, a trait with two `impl`s |
| M12 | closures and iterators | `map`/`filter`/`sum` chains |
| M13 | `&mut` inside arrays and structs (section 6, step 3) | `iter_mut`, sorting in place |
| M14 | quantifiers and `#[pure]` functions in contracts | a sorting function with its full contract |

M0 to M7 give a usable Rust version of what DIVA does today for C. M8 to M10 make it
useful on real code. M11 to M14 are what "full support" needs.

## 13. Testing

- `test/rust/<name>/<name>.rs`, run by `test/cli.sh` with `diva rust CMD`, as for
  `test/c/` and `test/ocaml/`.
- `test/rdiff.sh`: runs each program built by rustc in debug mode and with `diva rust
  run`, and compares the results and the panics, as `test/cdiff.sh` does for C.
- Unit tests of the frontend with `cargo test`: the type inference and the translation
  of each construct.
- The Lean tests of `Sexp.lean` for the new forms.

## 14. Changes to DIVA's core language

Most of Rust maps to the core language as it is. These changes are needed:
- groups of mutually recursive functions (also missing for C and OCaml);
- the context of a contract for a ref parameter: its value before and after the call
  (`old`), with the store, as for global variables;
- for M13 only, if the second option of section 6 isn't enough: a pointer to a slot of an
  array;
- for M14: quantifiers and calls of pure functions in `Term`.

Each change updates the semantics, the proofs in Lean, and the abstract interpreter.
They are the costly parts of this plan.

## 15. Risks

- **Type inference in the frontend.** It must find the types that rustc found. A mistake
  there changes the overflow checks. Mitigation: reject what isn't clear, test against
  rustc with `test/rdiff.sh`, and move to rust-analyzer's libraries if the inference
  grows too large.
- **Macros.** `syn` doesn't expand them. The frontend knows the standard ones
  (`assert!`, `panic!`, `vec!`, `println!`, `format!`, ...) and rejects the others.
  `macro_rules!` in the user's code is out of scope at first.
- **References inside data.** Section 6, step 3, may need a change of the core language,
  which is the largest cost.
- **Iterators.** Long chains with closures are common in Rust. Turning them into loops
  covers the usual cases. The others are rejected.
- **The contract crate.** Users must add `diva-contracts` as a dependency. It is small and
  has no dependency itself.
