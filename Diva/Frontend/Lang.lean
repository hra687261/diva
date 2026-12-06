/-!
# The languages that DIVA reads

Each command is built for one language (`diva CMD`, `diva ocaml CMD`, `diva c CMD`,
`diva rust CMD`), and reads the file with the frontend of that language.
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

end Diva
