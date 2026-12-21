import Diva.Core.Semantics

/-!
# Formulas of the proof obligations (trusted)

A `Formula` is a formula of a proof obligation, as data. `Formula.denote` gives its
meaning, a Lean `Prop`. The functions that build or simplify formulas are then proved
once about `denote`, instead of `simp` working on each program.

The integers, values and stores that a formula introduces (`forall_`) have no name: the
`i`-th one is `Term.tmp i`, `VTerm.tmp i` or `STerm.tmp i`, in the order of the `forall_`s
from the outside in. They never clash with the names of the program.
-/

namespace Diva

/-- A numbered entry of a formula: the integer or the value, or the store, of a `forall_`. -/
inductive Formula.Slot where
  | val (v : Value)
  | store (μ : Store)
  deriving Repr, Inhabited

instance : Coe Value Formula.Slot := ⟨.val⟩

/-- The slot of the integer `n`. -/
abbrev Formula.Slot.int (n : Int) : Formula.Slot := .val (.int n)

/-- The value of a slot, or `()` for a store. -/
@[simp] def Formula.Slot.value : Formula.Slot → Value
  | .val v => v
  | .store _ => .unit

/-- The store of a slot, or the empty store for a value. -/
@[simp] def Formula.Slot.toStore : Formula.Slot → Store
  | .store μ => μ
  | .val _ => []

/-- The kind of a numbered entry: an integer, a boolean, a value or a store. -/
inductive Formula.SlotKind where
  | int
  | bool
  | val
  | store
  deriving Repr, Inhabited, BEq, DecidableEq

/-- The Lean type of an entry of the kind `k`. -/
abbrev Formula.SlotKind.carrier : Formula.SlotKind → Type
  | .int => Int
  | .bool => Bool
  | .val => Value
  | .store => Store

/-- An entry of the kind `k`: `0`, `false`, `()` or the empty store. -/
def Formula.SlotKind.default : (k : Formula.SlotKind) → k.carrier
  | .int => 0
  | .bool => false
  | .val => .unit
  | .store => []

/-- The entry `x` of the kind `k`, as a slot. -/
abbrev Formula.SlotKind.slot : (k : Formula.SlotKind) → k.carrier → Formula.Slot
  | .int, n => .int n
  | .bool, b => .val (.bool b)
  | .val, v => .val v
  | .store, μ => .store μ

/-- The value `v` has the kind `k`: an integer for `int`, a boolean for `bool`, any value
    for `val`. A store is no value. -/
def Formula.SlotKind.Fits : Formula.SlotKind → Value → Prop
  | .int, v => ∃ n, v = .int n
  | .bool, v => ∃ b, v = .bool b
  | .val, _ => True
  | .store, _ => False

/-- A boolean term of a formula: a literal, the boolean name `x`, or the boolean of the
    `i`-th `forall_ .bool` around. -/
inductive Formula.BTerm where
  | lit (b : Bool)
  | var (x : Var)
  | tmp (i : Nat)
  deriving Repr, Inhabited, BEq, DecidableEq

mutual

/-- An integer term of a formula. `div` and `mod` round toward zero (`Int.tdiv`,
    `Int.tmod`), as `BinOp.denote` does. -/
inductive Formula.Term where
  | var (x : Var)
  /-- The integer of the `i`-th `forall_ .int` around. -/
  | tmp (i : Nat)
  | lit (n : Int)
  | add (a b : Formula.Term)
  | sub (a b : Formula.Term)
  | mul (a b : Formula.Term)
  | div (a b : Formula.Term)
  | mod (a b : Formula.Term)
  /-- The number of elements of the list `v` (`Value.length`). -/
  | len (v : Formula.VTerm)
  deriving Repr, Inhabited, BEq, DecidableEq

/-- A term of a formula for a value of the program, such as a list. -/
inductive Formula.VTerm where
  /-- The value of the name `x`. -/
  | var (x : Var)
  /-- The value of the `i`-th `forall_ .val` around. -/
  | tmp (i : Nat)
  | int (t : Formula.Term)
  | nil
  | cons (a b : Formula.VTerm)
  /-- The address `l` in the store, such as that of a global variable. -/
  | ref (l : Nat)
  /-- `()`, such as the argument of a function without parameters. -/
  | unit
  /-- The boolean `b`, such as a boolean argument. -/
  | bool (b : Formula.BTerm)
  deriving Repr, Inhabited, BEq, DecidableEq

end

/-- An operation on the store, with its arguments: `ref v`, `!r`, `r := v`,
    `Array.make n v`, `a.(i)`, `a.(i) <- v` and `Array.length a`. -/
inductive Formula.Op where
  | ref (v : Formula.VTerm)
  | deref (r : Formula.VTerm)
  | assign (r v : Formula.VTerm)
  | alloc (n v : Formula.VTerm)
  | get (a i : Formula.VTerm)
  | set (a i v : Formula.VTerm)
  | len (a : Formula.VTerm)
  deriving Repr, Inhabited, BEq, DecidableEq

/-- An operation on values that doesn't read the store: `C v`, `C` without argument
    (`C ()`), the argument of `v` if `v` is `C` applied to it, the record of the elements of
    the list `l`, `v.i` and `{v with i = w}`. -/
inductive Formula.VOp where
  | ctor (c : Var) (v : Formula.VTerm)
  | const (c : Var)
  | payload (c : Var) (v : Formula.VTerm)
  | record (l : Formula.VTerm)
  | field (i : Nat) (v : Formula.VTerm)
  | setField (i : Nat) (v w : Formula.VTerm)
  deriving Repr, Inhabited, BEq, DecidableEq

/-- A term of a formula for a store, built from the store at the start. -/
inductive Formula.STerm where
  /-- The store at the start. -/
  | init
  /-- The store after the operation `o` in the store `s`. -/
  | after (s : Formula.STerm) (o : Formula.Op)
  /-- The store of the `i`-th `forall_ .store` around, such as the store after a call. -/
  | tmp (i : Nat)
  deriving Repr, Inhabited, BEq, DecidableEq

/-- A formula. The names are integers (`allInt`, `exInt`) or booleans (`allBool`,
    `exBool`, `isTrue`).
    `forall_ k h p`: for every entry `x` of the kind `k` such that `h` holds, `p` holds,
    where `x` is the next `tmp`. An integer is a special case of a value. `forall_ .int`
    binds the bare `Int`, so `omega` can use it. -/
inductive Formula where
  | tt
  | ff
  /-- The boolean `b` is `true`. -/
  | isTrue (b : Formula.BTerm)
  | eq (a b : Formula.Term)
  | le (a b : Formula.Term)
  | lt (a b : Formula.Term)
  /-- `v` is a list whose tails are all lists (`Value.isProperList`). -/
  | isList (v : Formula.VTerm)
  /-- `v` is an integer (`Value.isInt`). -/
  | isInt (v : Formula.VTerm)
  | veq (a b : Formula.VTerm)
  /-- The operation `o` doesn't fail in the store `s`. -/
  | ok (s : Formula.STerm) (o : Formula.Op)
  /-- The operation `o` gives `v` in the store `s`. -/
  | gives (s : Formula.STerm) (o : Formula.Op) (v : Formula.VTerm)
  /-- `v` is a constructor applied to a value (`Value.isCtor`). -/
  | isCtor (v : Formula.VTerm)
  /-- The operation `o` on values doesn't fail. -/
  | vok (o : Formula.VOp)
  /-- The operation `o` on values gives `v`. -/
  | vgives (o : Formula.VOp) (v : Formula.VTerm)
  | not (p : Formula)
  | and (p q : Formula)
  | or (p q : Formula)
  | imp (p q : Formula)
  | iff (p q : Formula)
  | allInt (x : Var) (p : Formula)
  | exInt (x : Var) (p : Formula)
  | allBool (x : Var) (p : Formula)
  | exBool (x : Var) (p : Formula)
  /-- The postcondition of the body on the store `s` at the end and the values `ts`. -/
  | post (s : Formula.STerm) (ts : List Formula.VTerm)
  /-- The precondition of the contract of the function `f` on the arguments `ts` and the
      store `s`. -/
  | pre (f : Var) (ts : List Formula.VTerm) (s : Formula.STerm)
  /-- The postcondition of the contract of the function `f` on the arguments `ts`, the store
      `s` before, the result `r` and the store `s'` after. -/
  | postOf (f : Var) (ts : List Formula.VTerm) (s : Formula.STerm) (r : Formula.VTerm)
      (s' : Formula.STerm)
  /-- The stores `a` and `b` are the same. -/
  | seq (a b : Formula.STerm)
  | forall_ (k : Formula.SlotKind) (h p : Formula)
  deriving Repr, Inhabited, BEq, DecidableEq

namespace Formula

/-- The values of the names of a formula, the postcondition and the contracts, and the
    integers, values and stores of the `forall_`s around (`tmps`).
    An integer is there as `.int n`. Names are compared by their ids: the frontend gives each
    symbol its own id. -/
structure Env where
  ints : Var → Int := fun _ => 0
  bools : Var → Bool := fun _ => false
  vals : Var → Value := fun _ => .unit
  /-- The postcondition of the body, on the store at the end and values (`Formula.post`). -/
  post : Store → List Value → Prop := fun _ _ => False
  /-- The preconditions of the contracts, by function name, as in `FunSpec.pre`. -/
  pre : Var → List Value → Store → Prop := fun _ _ _ => False
  /-- The postconditions of the contracts, by function name, as in `FunSpec.post`. -/
  postOf : Var → List Value → Store → Value → Store → Prop := fun _ _ _ _ _ => False
  tmps : List Slot := []
  /-- The store at the start (`STerm.init`). -/
  store : Store := []

namespace Env

/-- `ρ` where the integer name `x` is `n`. -/
def setInt (ρ : Env) (x : Var) (n : Int) : Env :=
  { ρ with ints := fun y => if y.id = x.id then n else ρ.ints y }

/-- `ρ` where the boolean name `x` is `b`. -/
def setBool (ρ : Env) (x : Var) (b : Bool) : Env :=
  { ρ with bools := fun y => if y.id = x.id then b else ρ.bools y }

/-- `ρ` with the slots `vs` after its `tmps`. -/
def pushAll (ρ : Env) (vs : List Slot) : Env :=
  { ρ with tmps := ρ.tmps ++ vs }

/-- `ρ` with the integer `n` after its `tmps`. -/
def push (ρ : Env) (n : Int) : Env := ρ.pushAll [.int n]

/-- `ρ` with the value `v` after its `tmps`. -/
def pushV (ρ : Env) (v : Value) : Env := ρ.pushAll [v]

/-- `ρ` with the store `μ` after its `tmps`. -/
def pushS (ρ : Env) (μ : Store) : Env := ρ.pushAll [.store μ]

end Env

/-- The integer that `v` holds, or `0`. -/
def toInt : Value → Int
  | .int n => n
  | _ => 0

/-- The boolean that `v` holds, or `false`. -/
def toBool : Value → Bool
  | .bool b => b
  | _ => false

/-- The value of a boolean term. -/
def BTerm.denote (ρ : Env) : BTerm → Bool
  | .lit b => b
  | .var x => ρ.bools x
  | .tmp i => toBool (ρ.tmps.getD i (.val .unit)).value

mutual

/-- The value of an integer term. -/
def Term.denote (ρ : Env) : Term → Int
  | .var x => ρ.ints x
  | .tmp i => toInt (ρ.tmps.getD i (.val .unit)).value
  | .lit n => n
  | .add a b => a.denote ρ + b.denote ρ
  | .sub a b => a.denote ρ - b.denote ρ
  | .mul a b => a.denote ρ * b.denote ρ
  | .div a b => (a.denote ρ).tdiv (b.denote ρ)
  | .mod a b => (a.denote ρ).tmod (b.denote ρ)
  | .len v => (v.denote ρ).length

/-- The value of a value term. -/
def VTerm.denote (ρ : Env) : VTerm → Value
  | .var x => ρ.vals x
  | .tmp i => (ρ.tmps.getD i (.val .unit)).value
  | .int t => .int (t.denote ρ)
  | .nil => .nil
  | .cons a b => .cons (a.denote ρ) (b.denote ρ)
  | .ref l => .ref l
  | .unit => .unit
  | .bool b => .bool (b.denote ρ)

end

/-- The outcome of the operation `o` in the store `μ`, and the store after. -/
def Op.denote (ρ : Env) (μ : Store) : Op → Outcome × Store
  | .ref v => refV μ (v.denote ρ)
  | .deref r => (derefV μ (r.denote ρ), μ)
  | .assign r v => assignV μ (r.denote ρ) (v.denote ρ)
  | .alloc n v => allocV μ (n.denote ρ) (v.denote ρ)
  | .get a i => (getV μ (a.denote ρ) (i.denote ρ), μ)
  | .set a i v => setV μ (a.denote ρ) (i.denote ρ) (v.denote ρ)
  | .len a => (lenV μ (a.denote ρ), μ)

/-- The outcome of the operation `o` on values. -/
def VOp.denote (ρ : Env) : VOp → Outcome
  | .ctor c v => .ok (.ctor c (v.denote ρ))
  | .const c => .ok (.ctor c .unit)
  | .payload c v => payloadV c (v.denote ρ)
  | .record l => .ok (.record (l.denote ρ).elems)
  | .field i v => fieldV (v.denote ρ) i
  | .setField i v w => setFieldV (v.denote ρ) i (w.denote ρ)

/-- The store of a store term. -/
def STerm.denote (ρ : Env) : STerm → Store
  | .init => ρ.store
  | .after s o => (o.denote ρ (s.denote ρ)).2
  | .tmp i => (ρ.tmps.getD i (.val .unit)).toStore

/-- The meaning of a formula. -/
def denote (ρ : Env) : Formula → Prop
  | tt => True
  | ff => False
  | isTrue b => b.denote ρ = true
  | eq a b => a.denote ρ = b.denote ρ
  | le a b => a.denote ρ ≤ b.denote ρ
  | lt a b => a.denote ρ < b.denote ρ
  | isList v => (v.denote ρ).isProperList = true
  | isInt v => (v.denote ρ).isInt = true
  | veq a b => a.denote ρ = b.denote ρ
  | ok s o => (o.denote ρ (s.denote ρ)).1.isOk = true
  | gives s o v => (o.denote ρ (s.denote ρ)).1 = .ok (v.denote ρ)
  | isCtor v => (v.denote ρ).isCtor = true
  | vok o => (o.denote ρ).isOk = true
  | vgives o v => o.denote ρ = .ok (v.denote ρ)
  | not p => ¬ p.denote ρ
  | and p q => p.denote ρ ∧ q.denote ρ
  | or p q => p.denote ρ ∨ q.denote ρ
  | imp p q => p.denote ρ → q.denote ρ
  | iff p q => (p.denote ρ ↔ q.denote ρ)
  | allInt x p => ∀ n : Int, p.denote (ρ.setInt x n)
  | exInt x p => ∃ n : Int, p.denote (ρ.setInt x n)
  | allBool x p => ∀ b : Bool, p.denote (ρ.setBool x b)
  | exBool x p => ∃ b : Bool, p.denote (ρ.setBool x b)
  | post s ts => ρ.post (s.denote ρ) (ts.map (·.denote ρ))
  | pre f ts s => ρ.pre f (ts.map (·.denote ρ)) (s.denote ρ)
  | postOf f ts s r s' => ρ.postOf f (ts.map (·.denote ρ)) (s.denote ρ) (r.denote ρ) (s'.denote ρ)
  | seq a b => a.denote ρ = b.denote ρ
  | forall_ k h p => ∀ x : k.carrier,
    h.denote (ρ.pushAll [k.slot x]) → p.denote (ρ.pushAll [k.slot x])

/-! ## Terms and formulas that only read the first `k` tmps

Their meaning doesn't change when more tmps come after (`denote_pushAll`). -/

/-- Each `tmp i` of the boolean term has `i < k`. -/
def BTerm.Below (k : Nat) : BTerm → Prop
  | .lit _ | .var _ => True
  | .tmp i => i < k

mutual

/-- Each `tmp i` of the term has `i < k`. -/
def Term.Below (k : Nat) : Term → Prop
  | .var _ | .lit _ => True
  | .tmp i => i < k
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b => a.Below k ∧ b.Below k
  | .len v => v.Below k

/-- Each `tmp i` of the value term has `i < k`. -/
def VTerm.Below (k : Nat) : VTerm → Prop
  | .var _ | .nil | .ref _ | .unit => True
  | .tmp i => i < k
  | .int t => t.Below k
  | .bool b => b.Below k
  | .cons a b => a.Below k ∧ b.Below k

end

/-- Each `tmp i` of the arguments of the operation has `i < k`. -/
def Op.Below (k : Nat) : Op → Prop
  | .ref v | .deref v | .len v => v.Below k
  | .assign a b | .alloc a b | .get a b => a.Below k ∧ b.Below k
  | .set a i v => a.Below k ∧ i.Below k ∧ v.Below k

/-- Each `tmp i` of the arguments of the operation on values has `i < k`. -/
def VOp.Below (k : Nat) : VOp → Prop
  | .ctor _ v | .payload _ v | .record v | .field _ v => v.Below k
  | .const _ => True
  | .setField _ v w => v.Below k ∧ w.Below k

/-- Each `tmp i` of the store term has `i < k`. -/
def STerm.Below (k : Nat) : STerm → Prop
  | .init => True
  | .after s o => s.Below k ∧ o.Below k
  | .tmp i => i < k

/-- Each `tmp i` of the formula has `i < k`, and the formula has no `forall_`. -/
def Below (k : Nat) : Formula → Prop
  | tt | ff => True
  | isTrue b => b.Below k
  | eq a b | le a b | lt a b => a.Below k ∧ b.Below k
  | isList v => v.Below k
  | isInt v => v.Below k
  | veq a b => a.Below k ∧ b.Below k
  | ok s o => s.Below k ∧ o.Below k
  | gives s o v => s.Below k ∧ o.Below k ∧ v.Below k
  | isCtor v => v.Below k
  | vok o => o.Below k
  | vgives o v => o.Below k ∧ v.Below k
  | not p | allInt _ p | exInt _ p | allBool _ p | exBool _ p => p.Below k
  | and p q | or p q | imp p q | iff p q => p.Below k ∧ q.Below k
  | post s ts | pre _ ts s => s.Below k ∧ ∀ t ∈ ts, t.Below k
  | postOf _ ts s r s' => s.Below k ∧ s'.Below k ∧ r.Below k ∧ ∀ t ∈ ts, t.Below k
  | seq a b => a.Below k ∧ b.Below k
  | forall_ _ _ _ => False

theorem BTerm.Below.mono {k l : Nat} (hkl : k ≤ l) : ∀ {b : BTerm}, b.Below k → b.Below l
  | .lit _, _ | .var _, _ => trivial
  | .tmp _, h => Nat.lt_of_lt_of_le h hkl

mutual

theorem Term.Below.mono {k l : Nat} (hkl : k ≤ l) : ∀ {t : Term}, t.Below k → t.Below l
  | .var _, _ | .lit _, _ => trivial
  | .tmp _, h => Nat.lt_of_lt_of_le h hkl
  | .add _ _, ⟨ha, hb⟩ | .sub _ _, ⟨ha, hb⟩ | .mul _ _, ⟨ha, hb⟩ | .div _ _, ⟨ha, hb⟩
  | .mod _ _, ⟨ha, hb⟩ => ⟨Term.Below.mono hkl ha, Term.Below.mono hkl hb⟩
  | .len _, h => VTerm.Below.mono hkl h

theorem VTerm.Below.mono {k l : Nat} (hkl : k ≤ l) : ∀ {v : VTerm}, v.Below k → v.Below l
  | .var _, _ | .nil, _ | .ref _, _ | .unit, _ => trivial
  | .tmp _, h => Nat.lt_of_lt_of_le h hkl
  | .int _, h => Term.Below.mono hkl h
  | .bool _, h => BTerm.Below.mono hkl h
  | .cons _ _, ⟨ha, hb⟩ => ⟨VTerm.Below.mono hkl ha, VTerm.Below.mono hkl hb⟩

end

theorem Op.Below.mono {k l : Nat} (hkl : k ≤ l) : ∀ {o : Op}, o.Below k → o.Below l
  | .ref _, h | .deref _, h | .len _, h => VTerm.Below.mono hkl h
  | .assign _ _, ⟨ha, hb⟩ | .alloc _ _, ⟨ha, hb⟩ | .get _ _, ⟨ha, hb⟩ =>
    ⟨VTerm.Below.mono hkl ha, VTerm.Below.mono hkl hb⟩
  | .set _ _ _, ⟨ha, hi, hv⟩ =>
    ⟨VTerm.Below.mono hkl ha, VTerm.Below.mono hkl hi, VTerm.Below.mono hkl hv⟩

theorem VOp.Below.mono {k l : Nat} (hkl : k ≤ l) : ∀ {o : VOp}, o.Below k → o.Below l
  | .ctor _ _, h | .payload _ _, h | .record _, h | .field _ _, h => VTerm.Below.mono hkl h
  | .const _, _ => trivial
  | .setField _ _ _, ⟨hv, hw⟩ => ⟨VTerm.Below.mono hkl hv, VTerm.Below.mono hkl hw⟩

theorem STerm.Below.mono {k l : Nat} (hkl : k ≤ l) : ∀ {s : STerm}, s.Below k → s.Below l
  | .init, _ => trivial
  | .after _ _, ⟨hs, ho⟩ => ⟨STerm.Below.mono hkl hs, Op.Below.mono hkl ho⟩
  | .tmp _, h => Nat.lt_of_lt_of_le h hkl

theorem Below.mono {k l : Nat} (hkl : k ≤ l) : ∀ {p : Formula}, p.Below k → p.Below l
  | tt, _ | ff, _ => trivial
  | isTrue _, h => BTerm.Below.mono hkl h
  | eq _ _, ⟨ha, hb⟩ | le _ _, ⟨ha, hb⟩ | lt _ _, ⟨ha, hb⟩ => ⟨ha.mono hkl, hb.mono hkl⟩
  | isList _, h => VTerm.Below.mono hkl h
  | isInt _, h => VTerm.Below.mono hkl h
  | veq _ _, ⟨ha, hb⟩ => ⟨VTerm.Below.mono hkl ha, VTerm.Below.mono hkl hb⟩
  | ok _ _, ⟨hs, ho⟩ => ⟨STerm.Below.mono hkl hs, Op.Below.mono hkl ho⟩
  | gives _ _ _, ⟨hs, ho, hv⟩ =>
    ⟨STerm.Below.mono hkl hs, Op.Below.mono hkl ho, VTerm.Below.mono hkl hv⟩
  | isCtor _, h => VTerm.Below.mono hkl h
  | vok _, h => VOp.Below.mono hkl h
  | vgives _ _, ⟨ho, hv⟩ => ⟨VOp.Below.mono hkl ho, VTerm.Below.mono hkl hv⟩
  | not p, h | allInt _ p, h | exInt _ p, h | allBool _ p, h | exBool _ p, h =>
    Below.mono (p := p) hkl h
  | and _ _, ⟨hp, hq⟩ | or _ _, ⟨hp, hq⟩ | imp _ _, ⟨hp, hq⟩ | iff _ _, ⟨hp, hq⟩ =>
    ⟨hp.mono hkl, hq.mono hkl⟩
  | post _ _, ⟨hs, h⟩ | pre _ _ _, ⟨hs, h⟩ =>
    ⟨STerm.Below.mono hkl hs, fun t ht => (h t ht).mono hkl⟩
  | postOf _ _ _ _ _, ⟨hs, hs', hr, h⟩ =>
    ⟨STerm.Below.mono hkl hs, STerm.Below.mono hkl hs', VTerm.Below.mono hkl hr,
      fun t ht => (h t ht).mono hkl⟩
  | seq _ _, ⟨ha, hb⟩ => ⟨STerm.Below.mono hkl ha, STerm.Below.mono hkl hb⟩

/-- A tmp before the new ones keeps its value. -/
theorem getD_pushAll (ρ : Env) (vs : List Slot) {i : Nat} (h : i < ρ.tmps.length) :
    (ρ.pushAll vs).tmps.getD i (.val .unit) = ρ.tmps.getD i (.val .unit) := by
  simp only [Env.pushAll, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem BTerm.denote_pushAll (ρ : Env) (vs : List Slot) :
    ∀ {b : BTerm}, b.Below ρ.tmps.length → b.denote (ρ.pushAll vs) = b.denote ρ
  | .lit _, _ | .var _, _ => rfl
  | .tmp _, h => by simp only [BTerm.denote, getD_pushAll ρ vs h]

mutual

theorem Term.denote_pushAll (ρ : Env) (vs : List Slot) :
    ∀ {t : Term}, t.Below ρ.tmps.length → t.denote (ρ.pushAll vs) = t.denote ρ
  | .var _, _ | .lit _, _ => rfl
  | .tmp _, h => by simp only [Term.denote, getD_pushAll ρ vs h]
  | .add _ _, ⟨ha, hb⟩ | .sub _ _, ⟨ha, hb⟩ | .mul _ _, ⟨ha, hb⟩ | .div _ _, ⟨ha, hb⟩
  | .mod _ _, ⟨ha, hb⟩ => by
    simp only [Term.denote, Term.denote_pushAll ρ vs ha, Term.denote_pushAll ρ vs hb]
  | .len _, h => by simp only [Term.denote, VTerm.denote_pushAll ρ vs h]

theorem VTerm.denote_pushAll (ρ : Env) (vs : List Slot) :
    ∀ {v : VTerm}, v.Below ρ.tmps.length → v.denote (ρ.pushAll vs) = v.denote ρ
  | .var _, _ | .nil, _ | .ref _, _ | .unit, _ => rfl
  | .tmp _, h => by simp only [VTerm.denote, getD_pushAll ρ vs h]
  | .int _, h => by simp only [VTerm.denote, Term.denote_pushAll ρ vs h]
  | .bool _, h => by simp only [VTerm.denote, BTerm.denote_pushAll ρ vs h]
  | .cons _ _, ⟨ha, hb⟩ => by
    simp only [VTerm.denote, VTerm.denote_pushAll ρ vs ha, VTerm.denote_pushAll ρ vs hb]

end

theorem Op.denote_pushAll (ρ : Env) (vs : List Slot) (μ : Store) :
    ∀ {o : Op}, o.Below ρ.tmps.length → o.denote (ρ.pushAll vs) μ = o.denote ρ μ
  | .ref _, h | .deref _, h | .len _, h => by simp only [Op.denote, VTerm.denote_pushAll ρ vs h]
  | .assign _ _, ⟨ha, hb⟩ | .alloc _ _, ⟨ha, hb⟩ | .get _ _, ⟨ha, hb⟩ => by
    simp only [Op.denote, VTerm.denote_pushAll ρ vs ha, VTerm.denote_pushAll ρ vs hb]
  | .set _ _ _, ⟨ha, hi, hv⟩ => by
    simp only [Op.denote, VTerm.denote_pushAll ρ vs ha, VTerm.denote_pushAll ρ vs hi,
      VTerm.denote_pushAll ρ vs hv]

theorem VOp.denote_pushAll (ρ : Env) (vs : List Slot) :
    ∀ {o : VOp}, o.Below ρ.tmps.length → o.denote (ρ.pushAll vs) = o.denote ρ
  | .ctor _ _, h | .payload _ _, h | .record _, h | .field _ _, h => by
    simp only [VOp.denote, VTerm.denote_pushAll ρ vs h]
  | .const _, _ => rfl
  | .setField _ _ _, ⟨hv, hw⟩ => by
    simp only [VOp.denote, VTerm.denote_pushAll ρ vs hv, VTerm.denote_pushAll ρ vs hw]

theorem STerm.denote_pushAll (ρ : Env) (vs : List Slot) :
    ∀ {s : STerm}, s.Below ρ.tmps.length → s.denote (ρ.pushAll vs) = s.denote ρ
  | .init, _ => rfl
  | .after _ _, ⟨hs, ho⟩ => by
    simp only [STerm.denote, STerm.denote_pushAll ρ vs hs, Op.denote_pushAll ρ vs _ ho]
  | .tmp _, h => by simp only [STerm.denote, getD_pushAll ρ vs h]


theorem denote_pushAll (vs : List Slot) :
    ∀ {p : Formula} (ρ : Env), p.Below ρ.tmps.length → (p.denote (ρ.pushAll vs) ↔ p.denote ρ)
  | tt, _, _ | ff, _, _ => Iff.rfl
  | isTrue _, ρ, h => by simp only [denote, BTerm.denote_pushAll ρ vs h]
  | eq _ _, ρ, ⟨ha, hb⟩ | le _ _, ρ, ⟨ha, hb⟩ | lt _ _, ρ, ⟨ha, hb⟩ => by
    simp only [denote, Term.denote_pushAll ρ vs ha, Term.denote_pushAll ρ vs hb]
  | isList _, ρ, h => by simp only [denote, VTerm.denote_pushAll ρ vs h]
  | isInt _, ρ, h => by simp only [denote, VTerm.denote_pushAll ρ vs h]
  | veq _ _, ρ, ⟨ha, hb⟩ => by
    simp only [denote, VTerm.denote_pushAll ρ vs ha, VTerm.denote_pushAll ρ vs hb]
  | ok _ _, ρ, ⟨hs, ho⟩ => by
    simp only [denote, STerm.denote_pushAll ρ vs hs, Op.denote_pushAll ρ vs _ ho]
  | gives _ _ _, ρ, ⟨hs, ho, hv⟩ => by
    simp only [denote, STerm.denote_pushAll ρ vs hs, Op.denote_pushAll ρ vs _ ho,
      VTerm.denote_pushAll ρ vs hv]
  | isCtor _, ρ, h => by simp only [denote, VTerm.denote_pushAll ρ vs h]
  | vok _, ρ, h => by simp only [denote, VOp.denote_pushAll ρ vs h]
  | vgives _ _, ρ, ⟨ho, hv⟩ => by
    simp only [denote, VOp.denote_pushAll ρ vs ho, VTerm.denote_pushAll ρ vs hv]
  | not p, ρ, h => not_congr (denote_pushAll vs ρ h)
  | and p q, ρ, ⟨hp, hq⟩ | or p q, ρ, ⟨hp, hq⟩ | imp p q, ρ, ⟨hp, hq⟩ | iff p q, ρ, ⟨hp, hq⟩ => by
    simp only [denote, denote_pushAll vs ρ hp, denote_pushAll vs ρ hq]
  | allInt x p, ρ, h => forall_congr' fun n => denote_pushAll vs (ρ.setInt x n) h
  | exInt x p, ρ, h => exists_congr fun n => denote_pushAll vs (ρ.setInt x n) h
  | allBool x p, ρ, h => forall_congr' fun b => denote_pushAll vs (ρ.setBool x b) h
  | exBool x p, ρ, h => exists_congr fun b => denote_pushAll vs (ρ.setBool x b) h
  | post s ts, ρ, ⟨hs, h⟩ | pre _ ts s, ρ, ⟨hs, h⟩ => by
    have hts : ts.map (·.denote (ρ.pushAll vs)) = ts.map (·.denote ρ) :=
      List.map_congr_left fun t ht => VTerm.denote_pushAll ρ vs (h t ht)
    simp only [denote, hts, STerm.denote_pushAll ρ vs hs]
    rfl
  | postOf _ ts s r s', ρ, ⟨hs, hs', hr, h⟩ => by
    have hts : ts.map (·.denote (ρ.pushAll vs)) = ts.map (·.denote ρ) :=
      List.map_congr_left fun t ht => VTerm.denote_pushAll ρ vs (h t ht)
    simp only [denote, hts, STerm.denote_pushAll ρ vs hs, STerm.denote_pushAll ρ vs hs',
      VTerm.denote_pushAll ρ vs hr]
    rfl
  | seq _ _, ρ, ⟨ha, hb⟩ => by
    simp only [denote, STerm.denote_pushAll ρ vs ha, STerm.denote_pushAll ρ vs hb]
  | forall_ _ _ _, _, h => h.elim

end Formula

end Diva
