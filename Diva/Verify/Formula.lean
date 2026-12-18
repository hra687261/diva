import Diva.Core.Ast

/-!
# Formulas of the proof obligations (trusted)

A `Formula` is a formula of a proof obligation, as data. `Formula.denote` gives its
meaning, a Lean `Prop`. The functions that build or simplify formulas are then proved
once about `denote`, instead of `simp` working on each program.

A formula may name a predicate once (`letP`) and use it many times (`app`). The code after
a branch is such a predicate, used in each branch. So a formula stays as small as its
program.

The integers that a formula introduces (`allTmp`) have no name: the `i`-th one is
`Term.tmp i`, in the order of the `allTmp`s from the outside in. They never clash with
the names of the program.
-/

namespace Diva

/-- An integer term of a formula. `div` and `mod` round toward zero (`Int.tdiv`,
    `Int.tmod`), as `BinOp.denote` does. -/
inductive Formula.Term where
  | var (x : Var)
  /-- The integer of the `i`-th `allTmp` around. -/
  | tmp (i : Nat)
  | lit (n : Int)
  | add (a b : Term)
  | sub (a b : Term)
  | mul (a b : Term)
  | div (a b : Term)
  | mod (a b : Term)
  deriving Repr, Inhabited, BEq, DecidableEq

/-- A formula. The names are integers (`allInt`, `exInt`) or booleans (`allBool`,
    `exBool`, `bvar`). `letP k ps body rest` names `k` the predicate on the integers
    `ps` that `body` states, in `rest`. `app k ts` applies the predicate `k` to `ts`.
    `allTmp h p`: for every integer `n` such that `h` holds, `p` holds, where `n` is the
    next `Term.tmp`. -/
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
  | iff (p q : Formula)
  | allInt (x : Var) (p : Formula)
  | exInt (x : Var) (p : Formula)
  | allBool (x : Var) (p : Formula)
  | exBool (x : Var) (p : Formula)
  | app (k : Nat) (ts : List Formula.Term)
  | letP (k : Nat) (ps : List Var) (body rest : Formula)
  | allTmp (h p : Formula)
  deriving Repr, Inhabited, BEq, DecidableEq

namespace Formula

/-- The values of the names of a formula, the predicates named by `letP`, and the
    integers of the `allTmp`s around (`tmps`). Names are compared by their ids: the
    frontend gives each symbol its own id. -/
structure Env where
  ints : Var → Int := fun _ => 0
  bools : Var → Bool := fun _ => false
  preds : Nat → List Int → Prop := fun _ _ => False
  tmps : List Int := []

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

/-- `ρ` with the integers `ns` after its `tmps`. -/
def pushAll (ρ : Env) (ns : List Int) : Env :=
  { ρ with tmps := ρ.tmps ++ ns }

/-- `ρ` with the integer `n` after its `tmps`. -/
def push (ρ : Env) (n : Int) : Env := ρ.pushAll [n]

end Env

/-- The value of a term. -/
def Term.denote (ρ : Env) : Term → Int
  | .var x => ρ.ints x
  | .tmp i => ρ.tmps.getD i 0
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
  | iff p q => (p.denote ρ ↔ q.denote ρ)
  | allInt x p => ∀ n : Int, p.denote (ρ.setInt x n)
  | exInt x p => ∃ n : Int, p.denote (ρ.setInt x n)
  | allBool x p => ∀ b : Bool, p.denote (ρ.setBool x b)
  | exBool x p => ∃ b : Bool, p.denote (ρ.setBool x b)
  | app k ts => ρ.preds k (ts.map (·.denote ρ))
  | letP k ps body rest => rest.denote (ρ.setPred k fun ns => body.denote (ρ.setInts ps ns))
  | allTmp h p => ∀ n : Int, h.denote (ρ.push n) → p.denote (ρ.push n)

/-! ## Terms and formulas that only read the first `k` tmps

Their meaning doesn't change when more tmps come after (`denote_pushAll`). -/

/-- Each `tmp i` of the term has `i < k`. -/
def Term.Below (k : Nat) : Term → Prop
  | .var _ | .lit _ => True
  | .tmp i => i < k
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b => a.Below k ∧ b.Below k

/-- Each `tmp i` of the formula has `i < k`, and the formula has no `allTmp`. -/
def Below (k : Nat) : Formula → Prop
  | tt | ff | bvar _ => True
  | eq a b | le a b | lt a b => a.Below k ∧ b.Below k
  | not p | allInt _ p | exInt _ p | allBool _ p | exBool _ p => p.Below k
  | and p q | or p q | imp p q | iff p q | letP _ _ p q => p.Below k ∧ q.Below k
  | app _ ts => ∀ t ∈ ts, t.Below k
  | allTmp _ _ => False

theorem Term.Below.mono {k l : Nat} (hkl : k ≤ l) : ∀ {t : Term}, t.Below k → t.Below l
  | .var _, _ | .lit _, _ => trivial
  | .tmp _, h => Nat.lt_of_lt_of_le h hkl
  | .add _ _, ⟨ha, hb⟩ | .sub _ _, ⟨ha, hb⟩ | .mul _ _, ⟨ha, hb⟩ | .div _ _, ⟨ha, hb⟩
  | .mod _ _, ⟨ha, hb⟩ => ⟨ha.mono hkl, hb.mono hkl⟩

theorem Below.mono {k l : Nat} (hkl : k ≤ l) : ∀ {p : Formula}, p.Below k → p.Below l
  | tt, _ | ff, _ | bvar _, _ => trivial
  | eq _ _, ⟨ha, hb⟩ | le _ _, ⟨ha, hb⟩ | lt _ _, ⟨ha, hb⟩ => ⟨ha.mono hkl, hb.mono hkl⟩
  | not p, h | allInt _ p, h | exInt _ p, h | allBool _ p, h | exBool _ p, h =>
    Below.mono (p := p) hkl h
  | and _ _, ⟨hp, hq⟩ | or _ _, ⟨hp, hq⟩ | imp _ _, ⟨hp, hq⟩ | iff _ _, ⟨hp, hq⟩
  | letP _ _ _ _, ⟨hp, hq⟩ => ⟨hp.mono hkl, hq.mono hkl⟩
  | app _ _, h => fun t ht => (h t ht).mono hkl

theorem Term.denote_pushAll (ρ : Env) (ns : List Int) :
    ∀ {t : Term}, t.Below ρ.tmps.length → t.denote (ρ.pushAll ns) = t.denote ρ
  | .var _, _ | .lit _, _ => rfl
  | .tmp i, h => by
    simp only [Term.denote, Env.pushAll, List.getD_eq_getElem?_getD,
      List.getElem?_append_left h]
  | .add _ _, ⟨ha, hb⟩ | .sub _ _, ⟨ha, hb⟩ | .mul _ _, ⟨ha, hb⟩ | .div _ _, ⟨ha, hb⟩
  | .mod _ _, ⟨ha, hb⟩ => by
    simp only [Term.denote, denote_pushAll ρ ns ha, denote_pushAll ρ ns hb]

/-- `setInts` leaves the tmps as they are. -/
theorem Env.setInts_tmps (ρ : Env) : ∀ (xs : List Var) (ns : List Int),
    (ρ.setInts xs ns).tmps = ρ.tmps
  | x :: xs, n :: ns => Env.setInts_tmps (ρ.setInt x n) xs ns
  | [], _ | _ :: _, [] => rfl

/-- `setInts` and `pushAll` change different fields. -/
theorem Env.setInts_pushAll (ρ : Env) (ms : List Int) : ∀ (xs : List Var) (ns : List Int),
    (ρ.pushAll ms).setInts xs ns = (ρ.setInts xs ns).pushAll ms
  | x :: xs, n :: ns => Env.setInts_pushAll (ρ.setInt x n) ms xs ns
  | [], _ | _ :: _, [] => rfl

theorem denote_pushAll (ns : List Int) :
    ∀ {p : Formula} (ρ : Env), p.Below ρ.tmps.length → (p.denote (ρ.pushAll ns) ↔ p.denote ρ)
  | tt, _, _ | ff, _, _ | bvar _, _, _ => Iff.rfl
  | eq _ _, ρ, ⟨ha, hb⟩ | le _ _, ρ, ⟨ha, hb⟩ | lt _ _, ρ, ⟨ha, hb⟩ => by
    simp only [denote, Term.denote_pushAll ρ ns ha, Term.denote_pushAll ρ ns hb]
  | not p, ρ, h => not_congr (denote_pushAll ns ρ h)
  | and p q, ρ, ⟨hp, hq⟩ | or p q, ρ, ⟨hp, hq⟩ | imp p q, ρ, ⟨hp, hq⟩ | iff p q, ρ, ⟨hp, hq⟩ => by
    simp only [denote, denote_pushAll ns ρ hp, denote_pushAll ns ρ hq]
  | allInt x p, ρ, h => forall_congr' fun n => denote_pushAll ns (ρ.setInt x n) h
  | exInt x p, ρ, h => exists_congr fun n => denote_pushAll ns (ρ.setInt x n) h
  | allBool x p, ρ, h => forall_congr' fun b => denote_pushAll ns (ρ.setBool x b) h
  | exBool x p, ρ, h => exists_congr fun b => denote_pushAll ns (ρ.setBool x b) h
  | app k ts, ρ, h => by
    have hts : ts.map (·.denote (ρ.pushAll ns)) = ts.map (·.denote ρ) :=
      List.map_congr_left fun t ht => Term.denote_pushAll ρ ns (h t ht)
    simp only [denote, hts]
    rfl
  | letP k ps body rest, ρ, ⟨hb, hr⟩ => by
    have hP : (fun ms => body.denote ((ρ.pushAll ns).setInts ps ms)) =
        (fun ms => body.denote (ρ.setInts ps ms)) := by
      funext ms
      rw [Env.setInts_pushAll]
      apply propext
      exact denote_pushAll ns (ρ.setInts ps ms) (by rw [Env.setInts_tmps]; exact hb)
    simp only [denote, hP]
    exact denote_pushAll ns (ρ.setPred k _) hr
  | allTmp _ _, _, h => h.elim

end Formula

end Diva
