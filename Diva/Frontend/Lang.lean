/-!
# The languages that DIVA reads (trusted)

Each command is built for one language (`diva CMD`, `diva ocaml CMD`, `diva c CMD`,
`diva rust CMD`, `diva go CMD`), and reads the file with the frontend of that language.
-/

namespace Diva

/-- The language of the file that a command reads. -/
inductive Lang where
  /-- DIVA's native language: `diva CMD`. -/
  | diva
  /-- OCaml: `diva ocaml CMD`. -/
  | ocaml
  /-- C: `diva c CMD`. -/
  | c
  /-- Rust: `diva rust CMD`. -/
  | rust
  /-- Go: `diva go CMD`. -/
  | go
  deriving BEq

/-- Where a contract goes in the language `l`. -/
def Lang.contractPlace : Lang → String
  | .diva | .ocaml => "in a `(*@ ... *)` comment after the function"
  | .c => "in a `/*@ ... */` comment before the function"
  | .rust => "in the attributes `#[requires(...)]` and `#[ensures(...)]` of the function"
  | .go => "in comments `//@ requires ...` and `//@ ensures ...` before the function"


/-- The error of `run` on a program with nothing to run, in the language `l`. -/
def Lang.nothingToRun : Lang → String
  | .c | .rust | .go => "nothing to run: the program has no `main`"
  | .ocaml => "nothing to run: the program has no top-level expression (`let () = ...` or `;; e`)"
  | .diva => "nothing to run: the program has no top-level expression (`;; e`)"

end Diva
