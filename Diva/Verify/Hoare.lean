import Diva.Core.Semantics

/-!
# Contracts as triples, their proof rules, and the integer types (trusted)

`HoareTriple P e Q`: every run of `e` that starts where the precondition
`P` holds gives a value, and the postcondition `Q` holds for it. Runs that never end
are not covered (partial correctness).

Hoare logic usually has one proof rule per construct. Here they are not separate
theorems. Each one is a case of the proof of `wp_sound` (`Wp.lean`).
Only the rule of consequence is stated below: if `P' → P`, `HoareTriple P e Q` and
`Q → Q'`, then `HoareTriple P' e Q'`.
-/

namespace Diva

/-- A precondition: a property of the environment and the store before a run. -/
abbrev Pre := Env → Store → Prop

/-- A postcondition: a property of the value and the store after a run. -/
abbrev Post := Value → Store → Prop

/-- Every run of `e` from `ρ` and `μ` gives a value `v`, and `Q` holds for `v` and
    the final store. -/
def Holds (e : Expr) (Q : Post) (ρ : Env) (μ : Store) : Prop :=
  ∀ r μ', Eval ρ μ e r μ' → ∃ v, r = .ok v ∧ Q v μ'

/-- `e` meets the contract `P`, `Q`: `Holds e Q` from every environment and store
    where `P` holds. -/
def HoareTriple (P : Pre) (e : Expr) (Q : Post) : Prop :=
  ∀ ρ μ, P ρ μ → Holds e Q ρ μ

/-! ## The rule of consequence

A proved contract can be adapted: the precondition can ask for more, and the
postcondition can promise less. For example, `HoareTriple (x ≥ 0) e (result > 0)` gives
`HoareTriple (x ≥ 5) e (result ≥ 0)`. -/

/-- If `Q` holds after every run of `e`, and `Q` implies `Q'`, then `Q'` also holds. -/
theorem Holds.conseq {e : Expr} {Q Q' : Post} {ρ : Env} {μ : Store}
    (hQ : ∀ v μ, Q v μ → Q' v μ) (h : Holds e Q ρ μ) : Holds e Q' ρ μ := by
  intro r μ' he
  obtain ⟨v, hr, hq⟩ := h r μ' he
  exact ⟨v, hr, hQ v μ' hq⟩

/-- If `e` meets the contract `P`, `Q`, then `e` also meets `P'`, `Q'`, when `P'`
    implies `P` and `Q` implies `Q'`. -/
theorem HoareTriple.conseq {P P' : Pre} {e : Expr} {Q Q' : Post}
    (hP : ∀ ρ μ, P' ρ μ → P ρ μ) (hQ : ∀ v μ, Q v μ → Q' v μ) (h : HoareTriple P e Q) :
    HoareTriple P' e Q' := by
  intro ρ μ hp
  exact (h ρ μ (hP ρ μ hp)).conseq hQ

/-! The integer types: the contracts that `diva prove` writes say that a value of type
`int` of C is a signed integer of 32 bits, with `isSInt32`. `simp` unfolds these
predicates, so that `omega` sees the bounds. -/

/-- `x` is a signed integer of `bits` bits: from `-2^(bits-1)` to `2^(bits-1) - 1`. -/
@[simp] def isSInt (bits : Nat) (x : Int) : Prop := -2^(bits-1) ≤ x ∧ x ≤ 2^(bits-1) - 1

/-- `x` is an unsigned integer of `bits` bits: from `0` to `2^bits - 1`. -/
@[simp] def isUInt (bits : Nat) (x : Int) : Prop := 0 ≤ x ∧ x ≤ 2^bits - 1

@[simp] def isSInt8 (x : Int) : Prop := isSInt 8 x
@[simp] def isSInt16 (x : Int) : Prop := isSInt 16 x
/-- `x` is a signed integer of 32 bits, such as an `int` of C. -/
@[simp] def isSInt32 (x : Int) : Prop := isSInt 32 x
@[simp] def isSInt64 (x : Int) : Prop := isSInt 64 x
@[simp] def isUInt8 (x : Int) : Prop := isUInt 8 x
@[simp] def isUInt16 (x : Int) : Prop := isUInt 16 x
@[simp] def isUInt32 (x : Int) : Prop := isUInt 32 x
@[simp] def isUInt64 (x : Int) : Prop := isUInt 64 x

/-! ## Arrays in contracts

A contract reads an array parameter through the store: its length, and its elements. -/

/-- The elements of the array `a` in `μ`, or none if `a` isn't an array of `μ`. -/
def Store.cells (μ : Store) : Value → List Value
  | .arr l => μ[l]?.getD []
  | _ => []

/-- The number of elements of the array `a` in `μ`, or `0` if `a` isn't an array. -/
def Store.alen (μ : Store) (a : Value) : Int := (μ.cells a).length

/-- The integer at the index `i` of the array `a` in `μ`, or `0` if there is none. -/
def Store.elem (μ : Store) (a : Value) (i : Int) : Int :=
  match (μ.cells a)[i.toNat]? with
  | some (.int n) => n
  | _ => 0

/-- `a` is an array of `μ`, and each of its elements is an integer `n` such that `p n`.
    Irreducible, so that `intro` keeps it whole. -/
@[irreducible] def Store.elemsIn (μ : Store) (a : Value) (p : Int → Prop) : Prop :=
  ∃ l c, a = .arr l ∧ μ[l]? = some c ∧ ∀ v ∈ c, ∃ n, v = .int n ∧ p n

/-- `μ'` is `μ` after writes to the arrays `ws` only: each array of `ws` keeps its length,
    and each other cell is the same. Irreducible, so that `intro` keeps it whole. -/
@[irreducible] def Store.frame (μ μ' : Store) (ws : List Value) : Prop :=
  μ.length ≤ μ'.length ∧ ∀ l < μ.length,
    (.arr l ∈ ws → μ'[l]?.map List.length = μ[l]?.map List.length) ∧ (.arr l ∉ ws → μ'[l]? = μ[l]?)

end Diva
