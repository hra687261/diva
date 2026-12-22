import Diva.Core.Ast
import Diva.Core.Bits

/-!
# Operational semantics (trusted)

The big-step relation `Eval` is the meaning of the core language. The theorems of DIVA
are about `Eval`.
-/

namespace Diva

/-- Runtime values. -/
inductive Value where
  | int  : Int → Value
  | bool : Bool → Value
  | unit : Value
  | clos : Group → Var → Expr → List (Var × Value) → Value
  -- `fun x -> body` with its captured env. The first field is the group of functions
  -- that the body may call by name: `[]` for a `fun`, `[(f, x, body)]` for `let rec f x =
  -- body`, and all the functions of `let rec ... and ...`.
  | nil  : Value
  | cons : Value → Value → Value
  | arr  : Nat → Value  -- the address of an array in the store
  | ref  : Nat → Value  -- the address of a ref in the store
  | ctor : Var → Value → Value  -- `C v`: the constructor `C` applied to `v`
  | record : List Value → Value  -- the record of these fields
  deriving Repr, Inhabited, BEq

/-- Variable environment. -/
abbrev Env := List (Var × Value)

/-- The store: the contents of the arrays and refs, by address (a ref holds one
value). An array's length never changes. -/
abbrev Store := List (List Value)

/-- Runtime errors, and raised exceptions (`exn v`: the exception `v`, a constructor applied to its argument). -/
inductive Err where
  | divZero | assertFail | typeError | unbound | outOfBounds
  /-- A shift by a negative amount. -/
  | badShift
  | exn : Value → Err
  deriving Repr, Inhabited, BEq

/-- The result of an evaluation: a value or a runtime error. -/
inductive Outcome where
  | ok  : Value → Outcome
  | err : Err → Outcome
  deriving Repr, Inhabited

/-- The outcome is a value, not an error. -/
def Outcome.isOk : Outcome → Bool
  | .ok _ => true
  | .err _ => false

/-- Denotation of a binary operator on values.
Ill-typed operands (e.g. `true + 1`) give `typeError`, division by zero gives
`divZero`, a shift by a negative amount gives `badShift`. `>>` rounds down.
`Eval`'s `binop` rule is stated over this so there is one place defining what
each operator means. -/
def BinOp.denote : BinOp → Value → Value → Outcome
  | .add, .int x, .int y => .ok (.int (x + y))
  | .sub, .int x, .int y => .ok (.int (x - y))
  | .mul, .int x, .int y => .ok (.int (x * y))
  | .div, .int x, .int y => if y = 0 then .err .divZero else .ok (.int (x.tdiv y))
  | .mod, .int x, .int y => if y = 0 then .err .divZero else .ok (.int (x.tmod y))
  | .eq,  .int x, .int y => .ok (.bool (x == y))
  | .ne,  .int x, .int y => .ok (.bool (x != y))
  | .lt,  .int x, .int y => .ok (.bool (x < y))
  | .le,  .int x, .int y => .ok (.bool (x ≤ y))
  | .gt,  .int x, .int y => .ok (.bool (x > y))
  | .ge,  .int x, .int y => .ok (.bool (x ≥ y))
  | .band, .int x, .int y => .ok (.int (Bits.land x y))
  | .bor, .int x, .int y => .ok (.int (Bits.lor x y))
  | .bxor, .int x, .int y => .ok (.int (Bits.lxor x y))
  | .shl, .int x, .int y => if y < 0 then .err .badShift else .ok (.int (x <<< y.toNat))
  | .shr, .int x, .int y => if y < 0 then .err .badShift else .ok (.int (x >>> y.toNat))
  | .eq,  .bool x, .bool y => .ok (.bool (x == y))
  | .ne,  .bool x, .bool y => .ok (.bool (x != y))
  | .eq,  .unit, .unit   => .ok (.bool true)
  | .ne,  .unit, .unit   => .ok (.bool false)
  | _,    _,      _      => .err .typeError

/-! ## Store operations on values (like `BinOp.denote`) -/

/-- `Array.make n v`: a new array of `n` copies of `v`, at the next address. -/
def allocV (μ : Store) : Value → Value → Outcome × Store
  | .int n, v =>
    if n < 0 then (.err .outOfBounds, μ)
    else (.ok (.arr μ.length), μ ++ [List.replicate n.toNat v])
  | _, _ => (.err .typeError, μ)

/-- `a.(i)`. -/
def getV (μ : Store) : Value → Value → Outcome
  | .arr l, .int i =>
    match μ[l]? with
    | some arr => if 0 ≤ i ∧ i < arr.length then .ok arr[i.toNat]! else .err .outOfBounds
    | none => .err .outOfBounds
  | _, _ => .err .typeError

/-- `a.(i) <- v`. -/
def setV (μ : Store) : Value → Value → Value → Outcome × Store
  | .arr l, .int i, v =>
    match μ[l]? with
    | some arr =>
      if 0 ≤ i ∧ i < arr.length then (.ok .unit, μ.set l (arr.set i.toNat v))
      else (.err .outOfBounds, μ)
    | none => (.err .outOfBounds, μ)
  | _, _, _ => (.err .typeError, μ)

/-- `Array.length a`. -/
def lenV (μ : Store) : Value → Outcome
  | .arr l =>
    match μ[l]? with
    | some arr => .ok (.int arr.length)
    | none => .err .outOfBounds
  | _ => .err .typeError

/-- `ref v`: a new ref holding `v`, at the next address. -/
def refV (μ : Store) (v : Value) : Outcome × Store := (.ok (.ref μ.length), μ ++ [[v]])

/-- `!r`. -/
def derefV (μ : Store) : Value → Outcome
  | .ref l =>
    match μ[l]? with
    | some (v :: _) => .ok v
    | _ => .err .outOfBounds
  | _ => .err .typeError

/-- `r := v`. -/
def assignV (μ : Store) : Value → Value → Outcome × Store
  | .ref l, v =>
    match μ[l]? with
    | some _ => (.ok .unit, μ.set l [v])
    | none => (.err .outOfBounds, μ)
  | _, _ => (.err .typeError, μ)

/-- `v` without its constructor, if `v` is the constructor `c` applied to a value. -/
def payloadV (c : Var) : Value → Outcome
  | .ctor c' w => if c' = c then .ok w else .err .typeError
  | _ => .err .typeError

/-! ## Records -/

/-- The elements of the list `v`. `Expr.ofList fs` always gives a list, so `record fs`
    gets the record of the elements of `v`. -/
def Value.elems : Value → List Value
  | .cons h t => h :: t.elems
  | _ => []

/-- `e.i`, where `e` gives `v`: the field `i` of the record `v`. -/
def fieldV : Value → Nat → Outcome
  | .record vs, i =>
    match vs[i]? with
    | some w => .ok w
    | none => .err .typeError
  | _, _ => .err .typeError

/-- `{e with i = w}`, where `e` gives `v`: the record `v` with the field `i` replaced by
    `w`. -/
def setFieldV : Value → Nat → Value → Outcome
  | .record vs, i, w => if i < vs.length then .ok (.record (vs.set i w)) else .err .typeError
  | _, _, _ => .err .typeError

/-- The environment `ρ`, with each function of the group `fs` bound to its closure. -/
@[simp] def groupEnv (fs : Group) (ρ : Env) : Env :=
  fs.map (fun (g, y, c) => (g, .clos fs y c ρ)) ++ ρ

/-- The environment of a call of `clos fs x body ρ` on `va`: `ρ` with `x := va`, and with
the functions of the group `fs`, so that `body` can call them. -/
def callEnv (fs : Group) (x : Var) (ρ : Env) (va : Value) : Env :=
  (x, va) :: groupEnv fs ρ

def Value.isClos : Value → Bool
  | .clos .. => true
  | _ => false

def Value.isBool : Value → Bool
  | .bool _ => true
  | _ => false

def Value.isList : Value → Bool
  | .nil | .cons .. => true
  | _ => false

/-- The number of elements of the list `v`. A value that isn't a list has `0`. -/
def Value.lengthNat : Value → Nat
  | .nil => 0
  | .cons _ t => t.lengthNat + 1
  | _ => 0

/-- The number of elements of the list `v`, for the contracts: `length l`. It is the
    `Int` of a `Nat`, so `omega` knows that it isn't negative. -/
def Value.length (v : Value) : Int := v.lengthNat

/-- `v` is a list whose tails are all lists, as `Eval` builds them. A parameter of a
    contract that is a list has such a value. -/
def Value.isProperList : Value → Bool
  | .nil => true
  | .cons _ t => t.isProperList
  | _ => false

/-- `v` is an integer. -/
def Value.isInt : Value → Bool
  | .int _ => true
  | _ => false

/-- Each element of the list `v` is an integer. A parameter of a contract that is a list
    of integers has such a value.

    Needed before the core is not typed for now (and the typechecker is not trusted) -/
def Value.allInts : Value → Bool
  | .cons h t => h.isInt && t.allInts
  | _ => true

def Value.isCtor : Value → Bool
  | .ctor .. => true
  | _ => false

def Err.isExn : Err → Bool
  | .exn _ => true
  | _ => false

/-- Big-step semantics: `Eval ρ μ e r μ'` means `e`, run in `ρ` from store `μ`,
gives `r` and store `μ'`. Evaluation is left to right. Errors propagate.

A group `let rec ... and ...` is a chain of `letand` ending with a `letrec`. The rule
`letand` evaluates the whole chain at once, so the final `letrec` is never evaluated alone. -/
inductive Eval : Env → Store → Expr → Outcome → Store → Prop where
  | int  : Eval ρ μ (.int n) (.ok (.int n)) μ
  | bool : Eval ρ μ (.bool b) (.ok (.bool b)) μ
  | unit : Eval ρ μ .unit (.ok .unit) μ
  | nil  : Eval ρ μ .nil (.ok .nil) μ
  | var  : ρ.lookup x = some v → Eval ρ μ (.var x) (.ok v) μ
  | varErr : ρ.lookup x = none → Eval ρ μ (.var x) (.err .unbound) μ
  | lam  : Eval ρ μ (.lam x body) (.ok (.clos [] x body ρ)) μ
  | letrec {f x e1 ρ μ e2 r μ'} :
    Eval ((f, .clos [(f, x, e1)] x e1 ρ) :: ρ) μ e2 r μ' → Eval ρ μ (.letrec f x e1 e2) r μ'
  -- the whole group that the chain starts, then the code after it (`Expr.group`)
  | letand {f x e1 rest ρ μ r μ'} :
    Eval (groupEnv (Expr.letand f x e1 rest).group.1 ρ) μ (Expr.letand f x e1 rest).group.2
      r μ' →
    Eval ρ μ (.letand f x e1 rest) r μ'
  | app  :
    Eval ρ μ f (.ok (.clos s x body ρ')) μ₁ → Eval ρ μ₁ a (.ok va) μ₂ →
    Eval (callEnv s x ρ' va) μ₂ body r μ₃ →
    Eval ρ μ (.app f a) r μ₃
  | appNotFn :
    Eval ρ μ f (.ok vf) μ₁ → vf.isClos = false → Eval ρ μ₁ a (.ok va) μ₂ →
    Eval ρ μ (.app f a) (.err .typeError) μ₂
  | appErrF : Eval ρ μ f (.err k) μ₁ → Eval ρ μ (.app f a) (.err k) μ₁
  | appErrA :
    Eval ρ μ f (.ok vf) μ₁ → Eval ρ μ₁ a (.err k) μ₂ → Eval ρ μ (.app f a) (.err k) μ₂
  | letin :
    Eval ρ μ e1 (.ok v1) μ₁ → Eval ((x, v1) :: ρ) μ₁ e2 r μ₂ →
    Eval ρ μ (.letin x e1 e2) r μ₂
  | letinErr : Eval ρ μ e1 (.err k) μ₁ → Eval ρ μ (.letin x e1 e2) (.err k) μ₁
  | ifT  :
    Eval ρ μ c (.ok (.bool true)) μ₁ → Eval ρ μ₁ t r μ₂ → Eval ρ μ (.ite c t e) r μ₂
  | ifF  :
    Eval ρ μ c (.ok (.bool false)) μ₁ → Eval ρ μ₁ e r μ₂ → Eval ρ μ (.ite c t e) r μ₂
  | ifNotBool :
    Eval ρ μ c (.ok v) μ₁ → v.isBool = false →
    Eval ρ μ (.ite c t e) (.err .typeError) μ₁
  | ifErr : Eval ρ μ c (.err k) μ₁ → Eval ρ μ (.ite c t e) (.err k) μ₁
  | binop :
    Eval ρ μ a (.ok va) μ₁ → Eval ρ μ₁ b (.ok vb) μ₂ →
    Eval ρ μ (.binop op a b) (op.denote va vb) μ₂
  | binopErrL : Eval ρ μ a (.err k) μ₁ → Eval ρ μ (.binop op a b) (.err k) μ₁
  | binopErrR :
    Eval ρ μ a (.ok va) μ₁ → Eval ρ μ₁ b (.err k) μ₂ →
    Eval ρ μ (.binop op a b) (.err k) μ₂
  | cons :
    Eval ρ μ a (.ok va) μ₁ → Eval ρ μ₁ b (.ok vb) μ₂ → vb.isList = true →
    Eval ρ μ (.cons a b) (.ok (.cons va vb)) μ₂
  | consNotList :
    Eval ρ μ a (.ok va) μ₁ → Eval ρ μ₁ b (.ok vb) μ₂ → vb.isList = false →
    Eval ρ μ (.cons a b) (.err .typeError) μ₂
  | consErrL : Eval ρ μ a (.err k) μ₁ → Eval ρ μ (.cons a b) (.err k) μ₁
  | consErrR :
    Eval ρ μ a (.ok va) μ₁ → Eval ρ μ₁ b (.err k) μ₂ → Eval ρ μ (.cons a b) (.err k) μ₂
  | matchNil :
    Eval ρ μ s (.ok .nil) μ₁ → Eval ρ μ₁ n r μ₂ → Eval ρ μ (.matchList s n x xs c) r μ₂
  | matchCons :
    Eval ρ μ s (.ok (.cons vh vt)) μ₁ → Eval ((xs, vt) :: (x, vh) :: ρ) μ₁ c r μ₂ →
    Eval ρ μ (.matchList s n x xs c) r μ₂
  | matchNotList :
    Eval ρ μ s (.ok v) μ₁ → v.isList = false →
    Eval ρ μ (.matchList s n x xs c) (.err .typeError) μ₁
  | matchErr :
    Eval ρ μ s (.err k) μ₁ → Eval ρ μ (.matchList s n x xs c) (.err k) μ₁
  | assert : Eval ρ μ c (.ok (.bool true)) μ₁ → Eval ρ μ (.assert c) (.ok .unit) μ₁
  | assertF :
    Eval ρ μ c (.ok (.bool false)) μ₁ → Eval ρ μ (.assert c) (.err .assertFail) μ₁
  | assertNotBool :
    Eval ρ μ c (.ok v) μ₁ → v.isBool = false →
    Eval ρ μ (.assert c) (.err .typeError) μ₁
  | assertErr : Eval ρ μ c (.err k) μ₁ → Eval ρ μ (.assert c) (.err k) μ₁
  | alloc :
    Eval ρ μ n (.ok vn) μ₁ → Eval ρ μ₁ v (.ok vv) μ₂ →
    Eval ρ μ (.alloc site n v) (allocV μ₂ vn vv).1 (allocV μ₂ vn vv).2
  | allocErrN : Eval ρ μ n (.err k) μ₁ → Eval ρ μ (.alloc site n v) (.err k) μ₁
  | allocErrV :
    Eval ρ μ n (.ok vn) μ₁ → Eval ρ μ₁ v (.err k) μ₂ →
    Eval ρ μ (.alloc site n v) (.err k) μ₂
  | get :
    Eval ρ μ a (.ok va) μ₁ → Eval ρ μ₁ i (.ok vi) μ₂ →
    Eval ρ μ (.get a i) (getV μ₂ va vi) μ₂
  | getErrA : Eval ρ μ a (.err k) μ₁ → Eval ρ μ (.get a i) (.err k) μ₁
  | getErrI :
    Eval ρ μ a (.ok va) μ₁ → Eval ρ μ₁ i (.err k) μ₂ → Eval ρ μ (.get a i) (.err k) μ₂
  | set :
    Eval ρ μ a (.ok va) μ₁ → Eval ρ μ₁ i (.ok vi) μ₂ → Eval ρ μ₂ v (.ok vv) μ₃ →
    Eval ρ μ (.set a i v) (setV μ₃ va vi vv).1 (setV μ₃ va vi vv).2
  | setErrA : Eval ρ μ a (.err k) μ₁ → Eval ρ μ (.set a i v) (.err k) μ₁
  | setErrI :
    Eval ρ μ a (.ok va) μ₁ → Eval ρ μ₁ i (.err k) μ₂ → Eval ρ μ (.set a i v) (.err k) μ₂
  | setErrV :
    Eval ρ μ a (.ok va) μ₁ → Eval ρ μ₁ i (.ok vi) μ₂ → Eval ρ μ₂ v (.err k) μ₃ →
    Eval ρ μ (.set a i v) (.err k) μ₃
  | len : Eval ρ μ a (.ok va) μ₁ → Eval ρ μ (.len a) (lenV μ₁ va) μ₁
  | lenErr : Eval ρ μ a (.err k) μ₁ → Eval ρ μ (.len a) (.err k) μ₁
  | listLen :
    Eval ρ μ a (.ok va) μ₁ → va.isList = true →
    Eval ρ μ (.listLen a) (.ok (.int va.lengthNat)) μ₁
  | listLenNotList :
    Eval ρ μ a (.ok va) μ₁ → va.isList = false → Eval ρ μ (.listLen a) (.err .typeError) μ₁
  | listLenErr : Eval ρ μ a (.err k) μ₁ → Eval ρ μ (.listLen a) (.err k) μ₁
  | ref :
    Eval ρ μ e (.ok v) μ₁ → Eval ρ μ (.ref site e) (refV μ₁ v).1 (refV μ₁ v).2
  | refErr : Eval ρ μ e (.err k) μ₁ → Eval ρ μ (.ref site e) (.err k) μ₁
  | deref : Eval ρ μ r (.ok vr) μ₁ → Eval ρ μ (.deref r) (derefV μ₁ vr) μ₁
  | derefErr : Eval ρ μ r (.err k) μ₁ → Eval ρ μ (.deref r) (.err k) μ₁
  | assign :
    Eval ρ μ r (.ok vr) μ₁ → Eval ρ μ₁ e (.ok v) μ₂ →
    Eval ρ μ (.assign r e) (assignV μ₂ vr v).1 (assignV μ₂ vr v).2
  | assignErrR : Eval ρ μ r (.err k) μ₁ → Eval ρ μ (.assign r e) (.err k) μ₁
  | assignErrV :
    Eval ρ μ r (.ok vr) μ₁ → Eval ρ μ₁ e (.err k) μ₂ → Eval ρ μ (.assign r e) (.err k) μ₂
  | ctor : Eval ρ μ e (.ok v) μ₁ → Eval ρ μ (.ctor c e) (.ok (.ctor c v)) μ₁
  | ctorErr : Eval ρ μ e (.err k) μ₁ → Eval ρ μ (.ctor c e) (.err k) μ₁
  | raise :
    Eval ρ μ e (.ok v) μ₁ → v.isCtor = true → Eval ρ μ (.raise e) (.err (.exn v)) μ₁
  | raiseNotCtor :
    Eval ρ μ e (.ok v) μ₁ → v.isCtor = false → Eval ρ μ (.raise e) (.err .typeError) μ₁
  | raiseErr : Eval ρ μ e (.err k) μ₁ → Eval ρ μ (.raise e) (.err k) μ₁
  | tryOk : Eval ρ μ e (.ok v) μ₁ → Eval ρ μ (.tryw e x h) (.ok v) μ₁
  | tryCatch :
    Eval ρ μ e (.err (.exn v)) μ₁ → Eval ((x, v) :: ρ) μ₁ h r μ₂ → Eval ρ μ (.tryw e x h) r μ₂
  | tryErr :
    Eval ρ μ e (.err k) μ₁ → k.isExn = false → Eval ρ μ (.tryw e x h) (.err k) μ₁
  | ctorHit :
    Eval ρ μ s (.ok (.ctor c v)) μ₁ → Eval ((x, v) :: ρ) μ₁ hit r μ₂ →
    Eval ρ μ (.ctorCase s c x hit miss) r μ₂
  | ctorMiss :
    Eval ρ μ s (.ok (.ctor c' v)) μ₁ → c' ≠ c → Eval ρ μ₁ miss r μ₂ →
    Eval ρ μ (.ctorCase s c x hit miss) r μ₂
  | ctorCaseNotCtor :
    Eval ρ μ s (.ok v) μ₁ → v.isCtor = false →
    Eval ρ μ (.ctorCase s c x hit miss) (.err .typeError) μ₁
  | ctorCaseErr : Eval ρ μ s (.err k) μ₁ → Eval ρ μ (.ctorCase s c x hit miss) (.err k) μ₁
  | record :
    Eval ρ μ (Expr.ofList fs) (.ok v) μ₁ → Eval ρ μ (.record fs) (.ok (.record v.elems)) μ₁
  | recordErr :
    Eval ρ μ (Expr.ofList fs) (.err k) μ₁ → Eval ρ μ (.record fs) (.err k) μ₁
  | field : Eval ρ μ e (.ok v) μ₁ → Eval ρ μ (.field e i) (fieldV v i) μ₁
  | fieldErr : Eval ρ μ e (.err k) μ₁ → Eval ρ μ (.field e i) (.err k) μ₁
  | setField :
    Eval ρ μ e (.ok v) μ₁ → Eval ρ μ₁ w (.ok vw) μ₂ →
    Eval ρ μ (.setField e i w) (setFieldV v i vw) μ₂
  | setFieldErrR : Eval ρ μ e (.err k) μ₁ → Eval ρ μ (.setField e i w) (.err k) μ₁
  | setFieldErrV :
    Eval ρ μ e (.ok v) μ₁ → Eval ρ μ₁ w (.err k) μ₂ → Eval ρ μ (.setField e i w) (.err k) μ₂

/-- Evaluation is deterministic: the same expression, environment and store give
the same outcome and the same final store. -/
theorem Eval.deterministic {ρ : Env} {μ : Store} {e : Expr} {r₁ r₂ : Outcome}
    {μ₁ μ₂ : Store} (h₁ : Eval ρ μ e r₁ μ₁) (h₂ : Eval ρ μ e r₂ μ₂) :
    (r₁, μ₁) = (r₂, μ₂) := by
  induction h₁ generalizing r₂ μ₂
  case int env n => cases h₂; rfl
  case bool => cases h₂; rfl
  case unit => cases h₂; rfl
  case nil => cases h₂; rfl
  case var h =>
    cases h₂
    case var hl2 =>
      rw [h] at hl2
      injection hl2 with val_eq
      subst val_eq
      rfl
    case varErr hl2 => rw [h] at hl2; cases hl2
  case varErr h =>
    cases h₂
    case var hl2 => rw [h] at hl2; cases hl2
    case varErr hl2 => rfl
  case lam env name ebody => cases h₂; rfl
  case letrec h₂ =>
    cases h₂ with
    | letrec h2 => exact h₂ h2
  case letand ih =>
    cases h₂ with
    | letand h2 => exact ih h2
  case app ihf iha ihb =>
    cases h₂ with
    | app hf ha hb => cases ihf hf; cases iha ha; exact ihb hb
    | appNotFn hf hnc _ => cases ihf hf; cases hnc
    | appErrF hf => cases ihf hf
    | appErrA hf ha => cases ihf hf; cases iha ha
  case appNotFn hnc _ ihf iha =>
    cases h₂ with
    | app hf _ _ => cases ihf hf; cases hnc
    | appNotFn hf _ ha => cases ihf hf; cases iha ha; rfl
    | appErrF hf => cases ihf hf
    | appErrA hf ha => cases ihf hf; cases iha ha
  case appErrF ihf =>
    cases h₂ with
    | app hf _ _ => cases ihf hf
    | appNotFn hf _ _ => cases ihf hf
    | appErrF hf => cases ihf hf; rfl
    | appErrA hf _ => cases ihf hf
  case appErrA ihf iha =>
    cases h₂ with
    | app hf ha _ => cases ihf hf; cases iha ha
    | appNotFn hf _ ha => cases ihf hf; cases iha ha
    | appErrF hf => cases ihf hf
    | appErrA hf ha => cases ihf hf; cases iha ha; rfl
  case letin ih1 ih2 =>
    cases h₂ with
    | letin h1 h2 => cases ih1 h1; exact ih2 h2
    | letinErr h1 => cases ih1 h1
  case letinErr ih1 =>
    cases h₂ with
    | letin h1 _ => cases ih1 h1
    | letinErr h1 => cases ih1 h1; rfl
  case ifT ihc iht =>
    cases h₂ with
    | ifT hc ht => cases ihc hc; exact iht ht
    | ifF hc _ => cases ihc hc
    | ifNotBool hc hnb => cases ihc hc; cases hnb
    | ifErr hc => cases ihc hc
  case ifF ihc ihe =>
    cases h₂ with
    | ifT hc _ => cases ihc hc
    | ifF hc he => cases ihc hc; exact ihe he
    | ifNotBool hc hnb => cases ihc hc; cases hnb
    | ifErr hc => cases ihc hc
  case ifNotBool hnb ihc =>
    cases h₂ with
    | ifT hc _ => cases ihc hc; cases hnb
    | ifF hc _ => cases ihc hc; cases hnb
    | ifNotBool hc _ => cases ihc hc; rfl
    | ifErr hc => cases ihc hc
  case ifErr ihc =>
    cases h₂ with
    | ifT hc _ => cases ihc hc
    | ifF hc _ => cases ihc hc
    | ifNotBool hc _ => cases ihc hc
    | ifErr hc => cases ihc hc; rfl
  case binop iha ihb =>
    cases h₂ with
    | binop ha hb => cases iha ha; cases ihb hb; rfl
    | binopErrL ha => cases iha ha
    | binopErrR ha hb => cases iha ha; cases ihb hb
  case binopErrL iha =>
    cases h₂ with
    | binop ha _ => cases iha ha
    | binopErrL ha => cases iha ha; rfl
    | binopErrR ha _ => cases iha ha
  case binopErrR iha ihb =>
    cases h₂ with
    | binop ha hb => cases iha ha; cases ihb hb
    | binopErrL ha => cases iha ha
    | binopErrR ha hb => cases iha ha; cases ihb hb; rfl
  case cons hl iha ihb =>
    cases h₂ with
    | cons ha hb _ => cases iha ha; cases ihb hb; rfl
    | consNotList ha hb hl' => cases iha ha; cases ihb hb; rw [hl] at hl'; cases hl'
    | consErrL ha => cases iha ha
    | consErrR ha hb => cases iha ha; cases ihb hb
  case consNotList hl iha ihb =>
    cases h₂ with
    | cons ha hb hl' => cases iha ha; cases ihb hb; rw [hl] at hl'; cases hl'
    | consNotList ha hb _ => cases iha ha; cases ihb hb; rfl
    | consErrL ha => cases iha ha
    | consErrR ha hb => cases iha ha; cases ihb hb
  case consErrL iha =>
    cases h₂ with
    | cons ha _ _ => cases iha ha
    | consNotList ha _ _ => cases iha ha
    | consErrL ha => cases iha ha; rfl
    | consErrR ha _ => cases iha ha
  case consErrR iha ihb =>
    cases h₂ with
    | cons ha hb _ => cases iha ha; cases ihb hb
    | consNotList ha hb _ => cases iha ha; cases ihb hb
    | consErrL ha => cases iha ha
    | consErrR ha hb => cases iha ha; cases ihb hb; rfl
  case matchNil ihs ihn =>
    cases h₂ with
    | matchNil hs hn => cases ihs hs; exact ihn hn
    | matchCons hs _ => cases ihs hs
    | matchNotList hs hnl => cases ihs hs; cases hnl
    | matchErr hs => cases ihs hs
  case matchCons ihs ihc =>
    cases h₂ with
    | matchNil hs _ => cases ihs hs
    | matchCons hs hc => cases ihs hs; exact ihc hc
    | matchNotList hs hnl => cases ihs hs; cases hnl
    | matchErr hs => cases ihs hs
  case matchNotList hnl ihs =>
    cases h₂ with
    | matchNil hs _ => cases ihs hs; cases hnl
    | matchCons hs _ => cases ihs hs; cases hnl
    | matchNotList hs _ => cases ihs hs; rfl
    | matchErr hs => cases ihs hs
  case matchErr ihs =>
    cases h₂ with
    | matchNil hs _ => cases ihs hs
    | matchCons hs _ => cases ihs hs
    | matchNotList hs _ => cases ihs hs
    | matchErr hs => cases ihs hs; rfl
  case assert ihc =>
    cases h₂ with
    | assert hc => cases ihc hc; rfl
    | assertF hc => cases ihc hc
    | assertNotBool hc hnb => cases ihc hc; cases hnb
    | assertErr hc => cases ihc hc
  case assertF ihc =>
    cases h₂ with
    | assert hc => cases ihc hc
    | assertF hc => cases ihc hc; rfl
    | assertNotBool hc hnb => cases ihc hc; cases hnb
    | assertErr hc => cases ihc hc
  case assertNotBool hnb ihc =>
    cases h₂ with
    | assert hc => cases ihc hc; cases hnb
    | assertF hc => cases ihc hc; cases hnb
    | assertNotBool hc _ => cases ihc hc; rfl
    | assertErr hc => cases ihc hc
  case assertErr ihc =>
    cases h₂ with
    | assert hc => cases ihc hc
    | assertF hc => cases ihc hc
    | assertNotBool hc _ => cases ihc hc
    | assertErr hc => cases ihc hc; rfl
  case alloc ihn ihv =>
    cases h₂ with
    | alloc hn hv => cases ihn hn; cases ihv hv; rfl
    | allocErrN hn => cases ihn hn
    | allocErrV hn hv => cases ihn hn; cases ihv hv
  case allocErrN ihn =>
    cases h₂ with
    | alloc hn _ => cases ihn hn
    | allocErrN hn => cases ihn hn; rfl
    | allocErrV hn _ => cases ihn hn
  case allocErrV ihn ihv =>
    cases h₂ with
    | alloc hn hv => cases ihn hn; cases ihv hv
    | allocErrN hn => cases ihn hn
    | allocErrV hn hv => cases ihn hn; cases ihv hv; rfl
  case get iha ihi =>
    cases h₂ with
    | get ha hi => cases iha ha; cases ihi hi; rfl
    | getErrA ha => cases iha ha
    | getErrI ha hi => cases iha ha; cases ihi hi
  case getErrA iha =>
    cases h₂ with
    | get ha _ => cases iha ha
    | getErrA ha => cases iha ha; rfl
    | getErrI ha _ => cases iha ha
  case getErrI iha ihi =>
    cases h₂ with
    | get ha hi => cases iha ha; cases ihi hi
    | getErrA ha => cases iha ha
    | getErrI ha hi => cases iha ha; cases ihi hi; rfl
  case set iha ihi ihv =>
    cases h₂ with
    | set ha hi hv => cases iha ha; cases ihi hi; cases ihv hv; rfl
    | setErrA ha => cases iha ha
    | setErrI ha hi => cases iha ha; cases ihi hi
    | setErrV ha hi hv => cases iha ha; cases ihi hi; cases ihv hv
  case setErrA iha =>
    cases h₂ with
    | set ha _ _ => cases iha ha
    | setErrA ha => cases iha ha; rfl
    | setErrI ha _ => cases iha ha
    | setErrV ha _ _ => cases iha ha
  case setErrI iha ihi =>
    cases h₂ with
    | set ha hi _ => cases iha ha; cases ihi hi
    | setErrA ha => cases iha ha
    | setErrI ha hi => cases iha ha; cases ihi hi; rfl
    | setErrV ha hi _ => cases iha ha; cases ihi hi
  case setErrV iha ihi ihv =>
    cases h₂ with
    | set ha hi hv => cases iha ha; cases ihi hi; cases ihv hv
    | setErrA ha => cases iha ha
    | setErrI ha hi => cases iha ha; cases ihi hi
    | setErrV ha hi hv => cases iha ha; cases ihi hi; cases ihv hv; rfl
  case len iha =>
    cases h₂ with
    | len ha => cases iha ha; rfl
    | lenErr ha => cases iha ha
  case lenErr iha =>
    cases h₂ with
    | len ha => cases iha ha
    | lenErr ha => cases iha ha; rfl
  case listLen hl iha =>
    cases h₂ with
    | listLen ha _ => cases iha ha; rfl
    | listLenNotList ha hl' => cases iha ha; rw [hl] at hl'; cases hl'
    | listLenErr ha => cases iha ha
  case listLenNotList hl iha =>
    cases h₂ with
    | listLen ha hl' => cases iha ha; rw [hl] at hl'; cases hl'
    | listLenNotList ha _ => cases iha ha; rfl
    | listLenErr ha => cases iha ha
  case listLenErr iha =>
    cases h₂ with
    | listLen ha _ => cases iha ha
    | listLenNotList ha _ => cases iha ha
    | listLenErr ha => cases iha ha; rfl
  case ref ihe =>
    cases h₂ with
    | ref he => cases ihe he; rfl
    | refErr he => cases ihe he
  case refErr ihe =>
    cases h₂ with
    | ref he => cases ihe he
    | refErr he => cases ihe he; rfl
  case deref ihr =>
    cases h₂ with
    | deref hr => cases ihr hr; rfl
    | derefErr hr => cases ihr hr
  case derefErr ihr =>
    cases h₂ with
    | deref hr => cases ihr hr
    | derefErr hr => cases ihr hr; rfl
  case assign ihr ihe =>
    cases h₂ with
    | assign hr he => cases ihr hr; cases ihe he; rfl
    | assignErrR hr => cases ihr hr
    | assignErrV hr he => cases ihr hr; cases ihe he
  case assignErrR ihr =>
    cases h₂ with
    | assign hr _ => cases ihr hr
    | assignErrR hr => cases ihr hr; rfl
    | assignErrV hr _ => cases ihr hr
  case assignErrV ihr ihe =>
    cases h₂ with
    | assign hr he => cases ihr hr; cases ihe he
    | assignErrR hr => cases ihr hr
    | assignErrV hr he => cases ihr hr; cases ihe he; rfl
  case ctor ihe =>
    cases h₂ with
    | ctor he => cases ihe he; rfl
    | ctorErr he => cases ihe he
  case ctorErr ihe =>
    cases h₂ with
    | ctor he => cases ihe he
    | ctorErr he => cases ihe he; rfl
  case raise hx ihe =>
    cases h₂ with
    | raise he _ => cases ihe he; rfl
    | raiseNotCtor he hx' => cases ihe he; rw [hx] at hx'; cases hx'
    | raiseErr he => cases ihe he
  case raiseNotCtor hx ihe =>
    cases h₂ with
    | raise he hx' => cases ihe he; rw [hx] at hx'; cases hx'
    | raiseNotCtor he _ => cases ihe he; rfl
    | raiseErr he => cases ihe he
  case raiseErr ihe =>
    cases h₂ with
    | raise he _ => cases ihe he
    | raiseNotCtor he _ => cases ihe he
    | raiseErr he => cases ihe he; rfl
  case tryOk ihe =>
    cases h₂ with
    | tryOk he => cases ihe he; rfl
    | tryCatch he _ => cases ihe he
    | tryErr he _ => cases ihe he
  case tryCatch ihe ihh =>
    cases h₂ with
    | tryOk he => cases ihe he
    | tryCatch he hh => cases ihe he; exact ihh hh
    | tryErr he hk => cases ihe he; cases hk
  case tryErr hk ihe =>
    cases h₂ with
    | tryOk he => cases ihe he
    | tryCatch he _ => cases ihe he; cases hk
    | tryErr he _ => cases ihe he; rfl
  case ctorHit ihs ihh =>
    cases h₂ with
    | ctorHit hs hh => cases ihs hs; exact ihh hh
    | ctorMiss hs hne _ => cases ihs hs; exact absurd rfl hne
    | ctorCaseNotCtor hs hnx => cases ihs hs; cases hnx
    | ctorCaseErr hs => cases ihs hs
  case ctorMiss hne _ ihs ihm =>
    cases h₂ with
    | ctorHit hs _ => cases ihs hs; exact absurd rfl hne
    | ctorMiss hs _ hm => cases ihs hs; exact ihm hm
    | ctorCaseNotCtor hs hnx => cases ihs hs; cases hnx
    | ctorCaseErr hs => cases ihs hs
  case ctorCaseNotCtor hnx ihs =>
    cases h₂ with
    | ctorHit hs _ => cases ihs hs; cases hnx
    | ctorMiss hs _ _ => cases ihs hs; cases hnx
    | ctorCaseNotCtor hs _ => cases ihs hs; rfl
    | ctorCaseErr hs => cases ihs hs
  case ctorCaseErr ihs =>
    cases h₂ with
    | ctorHit hs _ => cases ihs hs
    | ctorMiss hs _ _ => cases ihs hs
    | ctorCaseNotCtor hs _ => cases ihs hs
    | ctorCaseErr hs => cases ihs hs; rfl
  case record ihe =>
    cases h₂ with
    | record he => cases ihe he; rfl
    | recordErr he => cases ihe he
  case recordErr ihe =>
    cases h₂ with
    | record he => cases ihe he
    | recordErr he => cases ihe he; rfl
  case field ihe =>
    cases h₂ with
    | field he => cases ihe he; rfl
    | fieldErr he => cases ihe he
  case fieldErr ihe =>
    cases h₂ with
    | field he => cases ihe he
    | fieldErr he => cases ihe he; rfl
  case setField ihe ihw =>
    cases h₂ with
    | setField he hw => cases ihe he; cases ihw hw; rfl
    | setFieldErrR he => cases ihe he
    | setFieldErrV he hw => cases ihe he; cases ihw hw
  case setFieldErrR ihe =>
    cases h₂ with
    | setField he _ => cases ihe he
    | setFieldErrR he => cases ihe he; rfl
    | setFieldErrV he _ => cases ihe he
  case setFieldErrV ihe ihw =>
    cases h₂ with
    | setField he hw => cases ihe he; cases ihw hw
    | setFieldErrR he => cases ihe he
    | setFieldErrV he hw => cases ihe he; cases ihw hw; rfl

end Diva
