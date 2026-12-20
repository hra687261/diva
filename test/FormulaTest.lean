import Diva.Verify.Formula

/-!
# Formulas of the proof obligations

Each test states what `Formula.denote` gives for a formula, and checks it by `rfl`: Lean
computes the meaning, with no `simp`.
-/

open Diva Formula

local notation "vx" => (⟨0, "x"⟩ : Var)
local notation "vy" => (⟨1, "y"⟩ : Var)
local notation "vb" => (⟨2, "b"⟩ : Var)
local notation "vS" => (⟨3, "Some"⟩ : Var)
local notation "vN" => (⟨4, "None"⟩ : Var)

-- an atom on a name given by the environment
example : (le (.lit 0) (.var vx)).denote { ints := fun _ => 5 } = ((0 : Int) ≤ 5) := rfl

-- a quantifier binds its name: `x + x` reads the `n` of `∀ n`
example : (allInt vx (le (.lit 0) (.add (.var vx) (.var vx)))).denote {} =
    ∀ n : Int, 0 ≤ n + n := rfl

-- an inner quantifier on `x` hides the outer one, and `y` stays the outer one
example : (allInt vx (allInt vy (exInt vx (lt (.var vy) (.var vx))))).denote {} =
    ∀ _ : Int, ∀ m : Int, ∃ k : Int, m < k := rfl

-- a boolean name, and the connectives
example : (allBool vb (imp (bvar vb) (or (bvar vb) ff))).denote {} =
    ∀ b : Bool, b = true → b = true ∨ False := rfl

-- `letP` names `0 ≤ y` once, and each `app` uses it with its own argument
example : (allInt vx (letP 0 [vy] (le (.lit 0) (.var vy))
      (and (app 0 [.int (.lit 1)]) (app 0 [.int (.mul (.var vx) (.var vx))])))).denote {} =
    ∀ n : Int, (0 : Int) ≤ 1 ∧ 0 ≤ n * n := rfl

-- the body of `letP` sees the names of the place of `letP`, here `x`
example : (allInt vx (letP 0 [vy] (lt (.var vx) (.var vy))
      (app 0 [.int (.add (.var vx) (.lit 1))]))).denote {} =
    ∀ n : Int, n < n + 1 := rfl

-- `div` and `mod` round toward zero, as `BinOp.denote` does
example : (eq (.div (.lit (-7)) (.lit 2)) (.lit (-3))).denote {} := rfl
example : (eq (.mod (.lit (-7)) (.lit 2)) (.lit (-1))).denote {} := rfl

-- a formula with its proof: the meaning is a plain `Prop`, for `omega`
example : (allInt vx (imp (lt (.lit 0) (.var vx)) (le (.lit 1) (.var vx)))).denote {} := by
  show ∀ n : Int, 0 < n → 1 ≤ n
  omega

-- lists: `[1; 2]` is a list of length 2, and a numbered value is its tail
example : (isList (.cons (.int (.lit 1)) (.cons (.int (.lit 2)) .nil))).denote {} := rfl
example : (eq (.len (.cons (.int (.lit 1)) (.cons (.int (.lit 2)) .nil))) (.lit 2)).denote {} :=
  rfl
example : (forallVal (veq (.tmp 0) .nil) (eq (.len (.tmp 0)) (.lit 0))).denote {} := by
  show ∀ v : Value, v = .nil → (Value.length (([] ++ [v]).getD 0 .unit)) = 0
  intro v hv
  subst hv
  rfl

-- stores: `ref 1` makes a cell after the cells of the store at the start, `!` reads it, and
-- `:=` changes it
example : (ok (.after .init (.ref (.int (.lit 1)))) (.deref (.tmp 0))).denote
    { tmps := [Slot.val (.ref 0)] } := rfl
example : (gives (.after .init (.ref (.int (.lit 1)))) (.deref (.tmp 0)) (.int (.lit 1))).denote
    { tmps := [Slot.val (.ref 0)] } := rfl
example : (gives (.after (.after .init (.ref (.int (.lit 1)))) (.assign (.tmp 0) (.int (.lit 2))))
    (.deref (.tmp 0)) (.int (.lit 2))).denote { tmps := [Slot.val (.ref 0)] } := rfl
example : (gives .init (.ref (.int (.lit 0))) (.tmp 0)).denote
    { tmps := [Slot.val (.ref 1)], store := [[.unit]] } := rfl
-- `!r` fails where `r` isn't a reference
example : ¬ (ok .init (.deref (.int (.lit 1)))).denote {} := Bool.false_ne_true
-- arrays: `Array.make 2 0` has length 2, `a.(1) <- 5` changes its element `1`, and `a.(2)`
-- fails
example : (gives (.after .init (.alloc (.int (.lit 2)) (.int (.lit 0)))) (.len (.tmp 0))
    (.int (.lit 2))).denote { tmps := [Slot.val (.arr 0)] } := rfl
example : (gives (.after (.after .init (.alloc (.int (.lit 2)) (.int (.lit 0))))
      (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 5))))
    (.get (.tmp 0) (.int (.lit 1))) (.int (.lit 5))).denote { tmps := [Slot.val (.arr 0)] } := rfl
example : ¬ (ok (.after .init (.alloc (.int (.lit 2)) (.int (.lit 0))))
    (.get (.tmp 0) (.int (.lit 2)))).denote { tmps := [Slot.val (.arr 0)] } := Bool.false_ne_true
-- constructors: `payload` gives the argument of `Some 1` for `Some`, and fails for `None`
example : (vgives (.payload vS (.tmp 0)) (.int (.lit 1))).denote
    { tmps := [Slot.val (.ctor vS (.int 1))] } := rfl
example : ¬ (vok (.payload vN (.tmp 0))).denote { tmps := [Slot.val (.ctor vS (.int 1))] } :=
  Bool.false_ne_true
example : (isCtor (.tmp 0)).denote { tmps := [Slot.val (.ctor vN .unit)] } := rfl
-- records: `record` of the list `[1; 2]`, its field `1`, and the record with field `0` set to
-- `3`. Field `2` doesn't exist.
example : (vgives (.record (.cons (.int (.lit 1)) (.cons (.int (.lit 2)) .nil))) (.tmp 0)).denote
    { tmps := [Slot.val (.record [.int 1, .int 2])] } := rfl
example : (vgives (.field 1 (.tmp 0)) (.int (.lit 2))).denote
    { tmps := [Slot.val (.record [.int 1, .int 2])] } := rfl
example : ¬ (vok (.field 2 (.tmp 0))).denote { tmps := [Slot.val (.record [.int 1, .int 2])] } :=
  Bool.false_ne_true
example : (vgives (.setField 0 (.tmp 0) (.int (.lit 3))) (.tmp 1)).denote
    { tmps := [Slot.val (.record [.int 1, .int 2]), Slot.val (.record [.int 3, .int 2])] } := rfl
