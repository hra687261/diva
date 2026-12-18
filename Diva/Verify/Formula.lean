import Diva.Core.Ast

/-!
# Formulas of the proof obligations (trusted)

A `Formula` is a formula of a proof obligation, as data. `Formula.denote` gives its
meaning, a Lean `Prop`. The functions that build or simplify formulas are then proved
once about `denote`, instead of `simp` working on each program.

A formula may name a predicate once (`letP`) and use it many times (`app`). The code after
a branch is such a predicate, used in each branch. So a formula stays as small as its
program.
-/

namespace Diva

/-- An integer term of a formula. `div` and `mod` round toward zero (`Int.tdiv`,
    `Int.tmod`), as `BinOp.denote` does. -/
inductive Formula.Term where
  | var (x : Var)
  | lit (n : Int)
  | add (a b : Term)
  | sub (a b : Term)
  | mul (a b : Term)
  | div (a b : Term)
  | mod (a b : Term)
  deriving Repr, Inhabited, BEq

/-- A formula. The names are integers (`allInt`, `exInt`) or booleans (`allBool`,
    `exBool`, `bvar`). `letP k ps body rest` names `k` the predicate on the integers
    `ps` that `body` states, in `rest`. `app k ts` applies the predicate `k` to `ts`. -/
inductive Formula where
  | tt
  | ff
  | bvar (x : Var)
  | eq (a b : Formula.Term)
  | le (a b : Formula.Term)
  | lt (a b : Formula.Term)
  | not (p : Formula)
  | and (p q : Formula)
  | or (p q : Formula)
  | imp (p q : Formula)
  | allInt (x : Var) (p : Formula)
  | exInt (x : Var) (p : Formula)
  | allBool (x : Var) (p : Formula)
  | exBool (x : Var) (p : Formula)
  | app (k : Nat) (ts : List Formula.Term)
  | letP (k : Nat) (ps : List Var) (body rest : Formula)
  deriving Repr, Inhabited, BEq

namespace Formula

/-- The values of the names of a formula, and the predicates named by `letP`. Names are
    compared by their ids: the frontend gives each symbol its own id. -/
structure Env where
  ints : Var → Int := fun _ => 0
  bools : Var → Bool := fun _ => false
  preds : Nat → List Int → Prop := fun _ _ => False

namespace Env

/-- `ρ` where the integer name `x` is `n`. -/
def setInt (ρ : Env) (x : Var) (n : Int) : Env :=
  { ρ with ints := fun y => if y.id = x.id then n else ρ.ints y }

/-- `ρ` where the boolean name `x` is `b`. -/
def setBool (ρ : Env) (x : Var) (b : Bool) : Env :=
  { ρ with bools := fun y => if y.id = x.id then b else ρ.bools y }

/-- `ρ` where each name of `xs` is the integer at the same place in `ns`. -/
def setInts (ρ : Env) : List Var → List Int → Env
  | x :: xs, n :: ns => (ρ.setInt x n).setInts xs ns
  | _, _ => ρ

/-- `ρ` where the predicate `k` is `P`. -/
def setPred (ρ : Env) (k : Nat) (P : List Int → Prop) : Env :=
  { ρ with preds := fun j => if j = k then P else ρ.preds j }

end Env

/-- The value of a term. -/
def Term.denote (ρ : Env) : Term → Int
  | .var x => ρ.ints x
  | .lit n => n
  | .add a b => a.denote ρ + b.denote ρ
  | .sub a b => a.denote ρ - b.denote ρ
  | .mul a b => a.denote ρ * b.denote ρ
  | .div a b => (a.denote ρ).tdiv (b.denote ρ)
  | .mod a b => (a.denote ρ).tmod (b.denote ρ)

/-- The meaning of a formula. The body of `letP` sees the names and predicates of the
    place of `letP`, and its parameters. -/
def denote (ρ : Env) : Formula → Prop
  | tt => True
  | ff => False
  | bvar x => ρ.bools x = true
  | eq a b => a.denote ρ = b.denote ρ
  | le a b => a.denote ρ ≤ b.denote ρ
  | lt a b => a.denote ρ < b.denote ρ
  | not p => ¬ p.denote ρ
  | and p q => p.denote ρ ∧ q.denote ρ
  | or p q => p.denote ρ ∨ q.denote ρ
  | imp p q => p.denote ρ → q.denote ρ
  | allInt x p => ∀ n : Int, p.denote (ρ.setInt x n)
  | exInt x p => ∃ n : Int, p.denote (ρ.setInt x n)
  | allBool x p => ∀ b : Bool, p.denote (ρ.setBool x b)
  | exBool x p => ∃ b : Bool, p.denote (ρ.setBool x b)
  | app k ts => ρ.preds k (ts.map (·.denote ρ))
  | letP k ps body rest => rest.denote (ρ.setPred k fun ns => body.denote (ρ.setInts ps ns))

end Formula

end Diva
