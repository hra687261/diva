import Diva.Verify.VcSound

/-!
# Proof obligations as formulas

Each test shows the formula that `vc` gives for a small program, by `rfl`: Lean computes
the formula and its meaning. The postcondition `Q` of `vc` is on the store at the end and
the result. `resultPost` is the predicate `post` on them. The formula follows the
run: a `∀` for each numbered integer, and a `∧` for each condition. The `True`s are the
conditions of the code that can't fail. `simplify` removes them.
-/

open Diva Diva.Vc Formula

local notation "vx" => (⟨0, "x"⟩ : Var)
local notation "vy" => (⟨1, "y"⟩ : Var)
local notation "vf" => (⟨2, "f"⟩ : Var)

/-- `x` is a parameter: an integer that the formula names `x`. -/
def σx : List (Var × SVal) := [(vx, .int (.var vx))]

/-- The postcondition "the result is `()`", in any store. -/
def isUnit : STerm → SVal → Formula
  | _, .unit => .tt
  | _, _ => .ff

/-- The postcondition that always holds. -/
def any : STerm → SVal → Formula := fun _ _ => .tt

-- `let y = x + 1 in assert (x < y)`: the `let` gets the numbered integer `n`, with
-- `n = x + 1`. The `assert` reads `n`, not a copy of `x + 1`.
def letAssert : Expr :=
  .letin vy (.binop .add (.var vx) (.int 1)) (.assert (.binop .lt (.var vx) (.var vy)))

example (k : Int) : (vc [] [] σx 0 letAssert isUnit).denote { vars := fun _ => .int k } =
    (True ∧ ∀ n : Int, n = k + 1 → True ∧ k < n ∧ True) := rfl

-- `if x < 0 then 0 - x else x`: the result is the numbered integer `n`, with one fact per
-- branch. The division in the `else` branch must have a divisor that isn't `0` only when
-- that branch runs.
def absDiv : Expr :=
  .ite (.binop .lt (.var vx) (.int 0)) (.binop .sub (.int 0) (.var vx))
    (.binop .div (.int 10) (.var vx))

example (k : Int) : (vc [] [] σx 0 absDiv any).denote { vars := fun _ => .int k } =
    (True ∧ (k < 0 → True) ∧ (¬ k < 0 → ¬ k = 0) ∧
      ∀ n : Int, ((k < 0 → n = 0 - k) ∧ (¬ k < 0 → n = Int.tdiv 10 k)) → True) := rfl

-- Two `if`s in a row: the second one reads the numbered integer of the first, so the
-- formula has each branch once.
def twoIfs : Expr :=
  .letin vy (.ite (.binop .lt (.var vx) (.int 0)) (.int 0) (.var vx))
    (.ite (.binop .lt (.var vy) (.int 5)) (.var vy) (.int 5))

example (k : Int) : (vc [] [] σx 0 twoIfs any).denote { vars := fun _ => .int k } =
    (True ∧ ∀ a : Int, ((k < 0 → a = 0) ∧ (¬ k < 0 → a = k)) →
      ∀ b : Int, b = a →
        True ∧ ∀ c : Int, ((b < 5 → c = b) ∧ (¬ b < 5 → c = 5)) → True) := rfl

-- `f (x + 1)`, where `f` is a function of `Γ` with one parameter: the precondition `pre f`
-- of `f` on `x + 1` and the store `μ`. Then the result `r` and the store `μ'` after the call,
-- with the postcondition `postOf f` of `f`. The postcondition `post` of the body holds on
-- `μ'` and `r`.
def callF : Expr := .app (.var vf) (.binop .add (.var vx) (.int 1))

example (k : Int) (μ : Store) (Q : Store → List Value → Prop)
    (Pre : Var → List Value → Store → Prop)
    (Post : Var → List Value → Store → Value → Store → Prop) :
    (vc [] [(vf, some { arity := 1 })] σx 0 callF resultPost).denote
      { vars := fun _ => .int k, post := Q, pre := Pre, postOf := Post, store := μ } =
    (True ∧ Pre vf [.int (k + 1)] μ ∧ ∀ r : Int, True → ∀ μ' : Store,
      Post vf [.int (k + 1)] μ (.int r) μ' → Q μ' [.int r]) := rfl

-- A name defined by `let` as a function isn't covered: the call must name `f`.
example : vc [] [(vf, some { arity := 1 })] σx 0
    (.letin vy (.var vf) (.app (.var vy) (.var vx))) resultPost = .ff := rfl

-- `length (x :: [])`: the list is a term of the formula, and its length is `len` of that
-- term. The tail of `::` and the argument of `length` are written out, so they are lists:
-- their conditions are `True`.
example (k : Int) :
    (vc [] [] σx 0 (.listLen (.cons (.var vx) .nil)) resultPost).denote
      { vars := fun _ => .int k, post := fun _ ns => ns = [.int 1] } =
    (True ∧ True ∧ [Value.int (Value.cons (.int k) .nil).length] = [.int 1]) := rfl

-- `let y = [] in x :: y`: the `let` keeps the list term `[]`, with no numbered value.
example : vc [] [] σx 0 (.letin vy .nil (.cons (.var vx) (.var vy))) any =
    .and .tt .tt := rfl

-- `match [] with [] -> 1 | y :: t -> 2`: as an `if` on `[] = []`. The branch `::` names the
-- head and the tail first, with no facts here. `simplify` decides `[] = []`: only the branch `[]`
-- is left, and the result `r` is `1`.
example (k : Int) :
    (simplify (vc [] [] σx 0 (.matchList .nil (.int 1) vy (⟨3, "t"⟩ : Var) (.int 2))
      resultPost)).denote { vars := fun _ => .int k, post := fun _ ns => ns = [.int 1] } =
    (∀ _ : Value, True → ∀ _ : Value, True → ∀ r : Int, r = 1 → [Value.int r] = [.int 1]) := rfl

-- `length l`, where `l` is a parameter that is a list: `l` must be a list, which the formula
-- can't see, so the condition is `isList l`.
example (w : Value) :
    (vc [] [] (params [(vy, .val)]) 0 (.listLen (.var vy)) resultPost).denote
      { vars := fun _ => w, post := fun _ ns => ns = [.int 2] } =
    ((w.isProperList = true) ∧ [Value.int w.length] = [.int 2]) := rfl

-- `x + 1`, where the parameter `x` is a value, not known to be an integer: `x` must be an
-- integer (`isInt`), and the numbered integer `t0` is that integer.
example : vc [] [] (params [(vx, .val)]) 0 (.binop .add (.var vx) (.int 1)) resultPost =
    .and (.isInt (.var vx)) (.forall_ .int (.veq (.var vx) (.int (.tmp 0)))
      (.and .tt (.post .init [.int (.add (.tmp 0) (.lit 1))]))) := rfl

-- `x :: 1`: the tail isn't a list.
example : vc [] [] σx 0 (.cons (.var vx) (.int 1)) any = .ff := rfl

-- Code that `vc` doesn't cover yet gives `ff`.
example : vc [] [] σx 0 (.app (.var vx) (.int 1)) any = .ff := rfl

-- `vc_sound` in use: the formula of `letAssert`, proved by `omega`, gives `wp`, so the
-- program doesn't fail and gives `()`, for every integer `x`.
example (S : Contracts) (k : Int) (μ : Store) :
    wp S [] letAssert (fun c _ => c.value = .unit) [(vx, .int k)] μ := by
  refine vc_sound (locals := []) (Γ := []) (fs := []) (σ := σx) (n := 0) (Q := isUnit)
    (int := false)
    (ρF := { vars := fun _ => .int k, store := μ }) ?_ ⟨fun _ => rfl, fun h => by simp at h⟩ (fun _ _ h => by simp at h) rfl ?_ ?_ rfl ?_
  · show True ∧ ∀ n : Int, n = k + 1 → True ∧ k < n ∧ True
    refine ⟨trivial, fun n hn => ⟨trivial, ?_, trivial⟩⟩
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
  · intro ns st s c μ' hq hc _
    cases s with
    | unit =>
      obtain ⟨v, rfl, hv⟩ := hc
      exact hv
    | int _ | bool _ | val _ | fn _ _ _ _ | never => exact hq.elim

/-! ## The store -/

/-- `ref 1` in the store at the start. -/
def ref1 : Op := .ref (.int (.lit 1))

/-- The store after `ref 1`. -/
def s1 : STerm := .after .init ref1

-- `!(ref 1)`: the new reference is the numbered value `0`. `!` checks that the cell holds
-- a value, and names it `1`.
example : vc [] [] [] 0 (.deref (.ref 0 (.int 1))) any =
    .and (.ok .init ref1) (.forall_ .val (.gives .init ref1 (.tmp 0))
      (.and (.ok s1 (.deref (.tmp 0))) (.forall_ .val (.gives s1 (.deref (.tmp 0)) (.tmp 1)) .tt))) :=
  rfl

-- `ref 1 := 2`: `:=` checks that the reference is a cell of the store.
example : vc [] [] [] 0 (.assign (.ref 0 (.int 1)) (.int 2)) any =
    .and (.ok .init ref1) (.forall_ .val (.gives .init ref1 (.tmp 0))
      (.and (.ok s1 (.assign (.tmp 0) (.int (.lit 2)))) .tt)) := rfl

-- `x := 2`, where `x` is a global variable at the address `0`: the postcondition `post` on
-- the store at the end.
example : vc [] [] (params [] [(vx, 0)]) 0 (.assign (.var vx) (.int 2))
      (fun st _ => .post st []) =
    .and (.ok .init (.assign (.ref 0) (.int (.lit 2))))
      (.post (.after .init (.assign (.ref 0) (.int (.lit 2)))) []) := rfl

/-- `Array.make 2 0` in the store at the start. -/
def make2 : Op := .alloc (.int (.lit 2)) (.int (.lit 0))

-- `(Array.make 2 0).(1)`: the new array is the numbered value `0`. `.(1)` checks that `1`
-- is an index of the array, and names the element `1`.
example : vc [] [] [] 0 (.get (.alloc 0 (.int 2) (.int 0)) (.int 1)) any =
    .and (.ok .init make2) (.forall_ .val (.gives .init make2 (.tmp 0))
      (.and (.ok (.after .init make2) (.get (.tmp 0) (.int (.lit 1))))
        (.forall_ .val (.gives (.after .init make2) (.get (.tmp 0) (.int (.lit 1))) (.tmp 1)) .tt))) :=
  rfl

/-! ## Constructors -/

local notation "vS" => (⟨3, "Some"⟩ : Var)

-- `Some x`: the value is the numbered value `0`.
example : vc [] [] σx 0 (.ctor vS (.var vx)) any =
    .forall_ .val (.vgives (.ctor vS (.int (.var vx))) (.tmp 0)) .tt := rfl

-- `match Some x with Some y -> y + 1 | _ -> 0`, simplified: `s` is a constructor, and in the
-- branch `Some y`, `y` is the numbered value `1`, which must be an integer.
example : simplify (vc [] [] σx 0 (.ctorCase (.ctor vS (.var vx)) vS vy
      (.binop .add (.var vy) (.int 1)) (.int 0)) any) =
    .forall_ .val (.vgives (.ctor vS (.int (.var vx))) (.tmp 0))
      (.and (.isCtor (.tmp 0))
        (.forall_ .val (.imp (.vok (.payload vS (.tmp 0))) (.vgives (.payload vS (.tmp 0)) (.tmp 1)))
          (.imp (.vok (.payload vS (.tmp 0))) (.isInt (.tmp 1))))) := rfl

/-! ## Records -/

/-- The list `[x; 1]` as a value term. -/
def xOne : VTerm := .cons (.int (.var vx)) (.cons (.int (.lit 1)) .nil)

-- `{x; 1}.0`, simplified: the record is the numbered value `0`, and its field `0` must exist.
example : simplify (vc [] [] σx 0 (.field (.record [.var vx, .int 1]) 0) any) =
    .forall_ .val (.vgives (.record xOne) (.tmp 0)) (.vok (.field 0 (.tmp 0))) := rfl

-- `{{x; 1} with 1 = 2}`, simplified: the record must have a field `1`.
example : simplify (vc [] [] σx 0 (.setField (.record [.var vx, .int 1]) 1 (.int 2)) any) =
    .forall_ .val (.vgives (.record xOne) (.tmp 0)) (.vok (.setField 1 (.tmp 0) (.int (.lit 2)))) :=
  rfl

/-! ## Exceptions -/

local notation "vE" => (⟨3, "E"⟩ : Var)

-- `if x < 0 then raise E else x`, simplified: proved code never raises, so `x < 0` must not
-- hold.
example : simplify (vc [] [] σx 0
      (.ite (.binop .lt (.var vx) (.int 0)) (.raise (.ctor vE .unit)) (.var vx)) resultPost) =
    .and (.not (.lt (.var vx) (.lit 0))) (.post .init [.int (.var vx)]) := rfl

-- `try x with y -> 0`: the body must not raise, so the handler is left out.
example : vc [] [] σx 0 (.tryw (.var vx) vy (.int 0)) resultPost =
    .post .init [.int (.var vx)] := rfl
