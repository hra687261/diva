import Diva.Verify.Vc

/-!
# Proof obligations as formulas

Each test shows the formula that `vc` gives for a small program, by `rfl`: Lean computes
the formula and its meaning. The `True`s are the conditions of the code that can't fail.
A simplifier will remove them.
-/

open Diva Diva.Vc Formula

local notation "vx" => (⟨0, "x"⟩ : Var)
local notation "vy" => (⟨1, "y"⟩ : Var)

/-- `x` is a parameter: an integer that the formula names `x`. -/
def σx : List (Var × SVal) := [(vx, .int (.var vx))]

/-- The postcondition "the result is `()`". -/
def isUnit : SVal → Formula
  | .unit => .tt
  | _ => .ff

-- `let y = x + 1 in assert (x < y)`: the `let` gets the numbered integer `n`, with
-- `n = x + 1`. The `assert` reads `n`, not a copy of `x + 1`.
def letAssert : Expr :=
  .letin vy (.binop .add (.var vx) (.int 1)) (.assert (.binop .lt (.var vx) (.var vy)))

example (k : Int) : (vc [] σx 0 letAssert isUnit).denote { ints := fun _ => k } =
    ∀ n : Int, n = k + 1 →
      ((True ∧ True ∧ True) ∧ ((True ∧ True ∧ True) ∧ k < n)) ∧ True := rfl

-- `if x < 0 then 0 - x else x`: the result is the numbered integer `n`, with one fact per
-- branch. The division in the `else` branch must have a divisor that isn't `0` only when
-- that branch runs.
def absDiv : Expr :=
  .ite (.binop .lt (.var vx) (.int 0)) (.binop .sub (.int 0) (.var vx))
    (.binop .div (.int 10) (.var vx))

example (k : Int) : (vc [] σx 0 absDiv fun _ => .tt).denote { ints := fun _ => k } =
    ∀ n : Int, ((k < 0 → n = 0 - k) ∧ (¬ k < 0 → n = Int.tdiv 10 k)) →
      ((True ∧ True ∧ True) ∧ (k < 0 → True ∧ True ∧ True) ∧
        (¬ k < 0 → True ∧ True ∧ ¬ k = 0)) ∧ True := rfl

-- Two `if`s in a row: the second one reads the numbered integer of the first, so the
-- formula has each branch once.
def twoIfs : Expr :=
  .letin vy (.ite (.binop .lt (.var vx) (.int 0)) (.int 0) (.var vx))
    (.ite (.binop .lt (.var vy) (.int 5)) (.var vy) (.int 5))

example (k : Int) : (vc [] σx 0 twoIfs fun _ => .tt).denote { ints := fun _ => k } =
    ∀ a : Int, ((k < 0 → a = 0) ∧ (¬ k < 0 → a = k)) →
      ∀ b : Int, b = a →
        ∀ c : Int, ((b < 5 → c = b) ∧ (¬ b < 5 → c = 5)) →
          (((True ∧ True ∧ True) ∧ (k < 0 → True) ∧ (¬ k < 0 → True)) ∧
            ((True ∧ True ∧ True) ∧ (b < 5 → True) ∧ (¬ b < 5 → True))) ∧ True := rfl

-- Code that `vc` doesn't cover yet gives `ff`.
example : vc [] σx 0 (.app (.var vx) (.int 1)) (fun _ => .tt) = .ff := rfl

-- `vc_sound` in use: the formula of `letAssert`, proved by `omega`, gives `wp`, so the
-- program doesn't fail and gives `()`, for every integer `x`.
example (S : Contracts) (k : Int) (μ : Store) :
    wp S [] letAssert (fun c _ => c.value = .unit) [(vx, .int k)] μ := by
  refine vc_sound (Γ := []) (σ := σx) (n := 0) (Q := isUnit) (ρF := { ints := fun _ => k }) ?_ rfl
    ?_ ?_ ?_
  · show ∀ n : Int, n = k + 1 →
      ((True ∧ True ∧ True) ∧ ((True ∧ True ∧ True) ∧ k < n)) ∧ True
    intro n hn
    simp only [true_and, and_true]
    omega
  · intro y s hs
    by_cases hy : (y == vx) = true
    · simp only [σx, List.lookup, hy, Option.some.injEq] at hs ⊢
      subst hs
      exact ⟨_, rfl, rfl⟩
    · simp [σx, List.lookup, hy] at hs
  · intro p hp
    simp only [σx, List.mem_singleton] at hp
    subst hp
    trivial
  · intro ns s v hq hv
    cases s with
    | unit => exact hv
    | int _ | bool _ => exact hq.elim
