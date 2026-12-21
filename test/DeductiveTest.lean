import Diva.Core.Interp
import Diva.Verify.Wp
import Diva.Verify.Tactics

/-!
# Deductive verification: contracts

Each test proves a contract `HoareTriple P e Q` for every input. `hoareTriple_of_wp` reduces
it to "`P` implies `wp S [] e Q`", where `S` gives the contracts of the functions. `simp [wp, ...]` computes `wp` into arithmetic, and
`omega` proves it. No proof looks at the rules of `Eval`.

The programs are written as `Expr` terms, because the kernel can't run the parser.
-/

open Diva

-- The names of the programs below, with their ids (`Var`). They are notations, so that
-- `simp` sees the literals `⟨6, "x"⟩`, ... and can compare them.
local notation "vx" => (⟨6, "x"⟩ : Var)
local notation "vy" => (⟨7, "y"⟩ : Var)
local notation "vn" => (⟨8, "n"⟩ : Var)
local notation "vsum" => (⟨9, "sum"⟩ : Var)

/-- The precondition "`x` is an integer `n` such that `p n`". -/
def intIs (x : Var) (p : Int → Prop) : Pre :=
  fun ρ _ => ∃ n, ρ.lookup x = some (.int n) ∧ p n

/-- The postcondition "the result is an integer `m` such that `p m`". -/
def resIs (p : Int → Prop) : Post :=
  fun v _ => ∃ m, v = .int m ∧ p m

/-- If `x ≥ 0`, then `x + 1 > 0`. -/
example :
    HoareTriple (intIs vx (· ≥ 0)) (.binop .add (.var vx) (.int 1)) (resIs (· > 0)) := by
  apply hoareTriple_of_wp .none
  intro ρ μ ⟨n, hx, hn⟩
  simp [wp, hx, BinOp.denote, resIs]
  omega

/-- `abs`: `if x < 0 then 0 - x else x` is at least `0`, and at least `x`, for every
    integer `x`. -/
def absX : Expr :=
  .ite (.binop .lt (.var vx) (.int 0)) (.binop .sub (.int 0) (.var vx)) (.var vx)

example : HoareTriple (intIs vx (fun _ => True)) absX (resIs (· ≥ 0)) := by
  apply hoareTriple_of_wp .none
  intro ρ μ ⟨n, hx, _⟩
  simp [absX, wp, hx, BinOp.denote, Value.isBool, resIs]
  omega

/-- `max`: `if x < y then y else x` is at least `x` and at least `y`. The
    postcondition talks about the inputs, so the contract is stated for all `a`, `b`
    (called logical variables), with `x = a` and `y = b`. -/
example (a b : Int) :
    HoareTriple (fun ρ _ => ρ.lookup vx = some (.int a) ∧ ρ.lookup vy = some (.int b))
      (.ite (.binop .lt (.var vx) (.var vy)) (.var vy) (.var vx))
      (resIs (fun m => m ≥ a ∧ m ≥ b)) := by
  apply hoareTriple_of_wp .none
  intro ρ μ ⟨hx, hy⟩
  simp [wp, hx, hy, BinOp.denote, Value.isBool, resIs]
  omega

/-- `let y = x + x in assert (y >= x)`: the `assert` holds when `x ≥ 0`. A contract
    with the postcondition `True` says that the program doesn't fail. -/
example :
    HoareTriple (intIs vx (· ≥ 0))
      (.letin vy (.binop .add (.var vx) (.var vx))
        (.assert (.binop .ge (.var vy) (.var vx))))
      (fun _ _ => True) := by
  apply hoareTriple_of_wp .none
  intro ρ μ ⟨n, hx, hn⟩
  simp [wp, hx, BinOp.denote, List.lookup]
  omega

/-- `100 / (if x > 0 then x else 1)` doesn't divide by zero, for every integer `x`. -/
example :
    HoareTriple (intIs vx (fun _ => True))
      (.binop .div (.int 100) (.ite (.binop .gt (.var vx) (.int 0)) (.var vx) (.int 1)))
      (fun _ _ => True) := by
  apply hoareTriple_of_wp .none
  intro ρ μ ⟨n, hx, _⟩
  simp [wp, hx, BinOp.denote, Value.isBool]
  omega

/-! ## A wrong contract

`absX > 0` is wrong: `x = 0` gives `0`. The interpreter's run on `x = 0` is a
counterexample, and `eval_sound` turns it into a proof that the contract fails. -/

example : ¬ HoareTriple (intIs vx (fun _ => True)) absX (resIs (· > 0)) := by
  intro h
  have hrun : Eval [(vx, .int 0)] [] absX (.ok (.int 0)) [] := eval_sound (fuel := 10) rfl
  obtain ⟨v, hv, m, hm, hpos⟩ := h [(vx, .int 0)] [] ⟨0, rfl, trivial⟩ _ _ hrun
  cases hv
  cases hm
  omega

/-! ## Recursive functions

A `let rec` has a contract, given by name. `wp` asks for a proof that the body meets
the contract, assuming it at the recursive call. -/

/-- `let rec sum n = if n <= 0 then 0 else n + sum (n - 1) in sum x` -/
def sumX : Expr :=
  .letrec vsum vn
    (.ite (.binop .le (.var vn) (.int 0)) (.int 0)
      (.binop .add (.var vn) (.app (.var vsum) (.binop .sub (.var vn) (.int 1)))))
    (.app (.var vsum) (.var vx))

/-- The contract of `sum`: on an integer, it gives an integer `≥ 0`. -/
def sumContracts : Contracts := fun f =>
  if f = vsum then some fun _ =>
    { pre := fun | [va], _ => ∃ n, va = .int n | _, _ => False
      post := fun _ _ v _ => ∃ m, v = .int m ∧ m ≥ 0 }
  else none

/-- `sum x ≥ 0`, for every integer `x`. -/
example : HoareTriple (intIs vx (fun _ => True)) sumX (resIs (· ≥ 0)) := by
  apply hoareTriple_of_wp sumContracts
  intro ρ μ ⟨n, hx, _⟩
  simp [sumX, sumContracts, wp, hx, BinOp.denote, Value.isBool, List.lookup, callEnv,
    RecFun.clos, resIs, Expr.isLam, splitLams]
  omega

/-- `sum x > 0` is wrong: `x = 0` gives `0`. -/
example : ¬ HoareTriple (intIs vx (fun _ => True)) sumX (resIs (· > 0)) := by
  intro h
  have hrun : Eval [(vx, .int 0)] [] sumX (.ok (.int 0)) [] := eval_sound (fuel := 10) rfl
  obtain ⟨v, hv, m, hm, hpos⟩ := h [(vx, .int 0)] [] ⟨0, rfl, trivial⟩ _ _ hrun
  cases hv
  cases hm
  omega

/-- A record parameter: if `x` is the record `{a; b}`, `x.0 + x.1` gives `a + b`. -/
example (a b : Int) :
    HoareTriple (fun ρ _ => ρ.lookup vx = some (.record [.int a, .int b]))
      (.binop .add (.field (.var vx) 0) (.field (.var vx) 1)) (resIs (· = a + b)) := by
  apply hoareTriple_of_wp .none
  intro ρ μ hx
  simp [wp, hx, fieldV, BinOp.denote, resIs]

/-- `{x with 1 = 0}.1` is `0`, and reading the field 2 of `x` fails: its `wp` is `False`. -/
example (a b : Int) :
    HoareTriple (fun ρ _ => ρ.lookup vx = some (.record [.int a, .int b]))
      (.field (.setField (.var vx) 1 (.int 0)) 1) (resIs (· = 0)) := by
  apply hoareTriple_of_wp .none
  intro ρ μ hx
  simp [wp, hx, setFieldV, fieldV, resIs]

example (a b : Int) (ρ : Env) (μ : Store) (K : CPost)
    (hx : ρ.lookup vx = some (.record [.int a, .int b])) :
    ¬ wp .none [] (.field (.var vx) 2) K ρ μ := by
  simp [wp, hx, fieldV]

/-- A record with one expression per field: `{x + 1; x}.0` is `x + 1`. -/
example (a : Int) :
    HoareTriple (intIs vx (· = a))
      (.field (.record [.binop .add (.var vx) (.int 1), .var vx]) 0) (resIs (· = a + 1)) := by
  apply hoareTriple_of_wp .none
  intro ρ μ ⟨n, hx, hn⟩
  simp [wp, wpList, hx, hn, BinOp.denote, Value.isList, Value.elems, fieldV, resIs]
