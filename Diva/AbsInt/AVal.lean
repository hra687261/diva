import Diva.AbsInt.Domain
import Diva.Core.Semantics

/-!
# Abstract values (proved)

A `Flat A` describes a set of values of any kind: the integers by the numeric domain
`A`, booleans by value (`tt`, `ff`), and every other kind by a flag saying whether
the value may be of that kind.

An `AVal A` adds a *summary* for the closures it may be: called with an argument in
`pre`, they return a value in `res` (if they return), and fail only if `fails` is `true`.
Summaries are over `Flat`, so a closure returned by a closure loses its summary.
Which values an `AVal` describes is defined with `aeval` (`AVal.mem`, in
`Concrete.lean`).
-/

namespace Diva.AbsInt

open AbsDomain NumDomain

/-- An abstract value, without function summaries (see `AVal`). One field per kind, since
    the values it describes may be of several kinds (in `let id x = x in id 1; id []`,
    `x` is an integer or a list). The fields after `record` describe the parts
    of values. Only the unproved analysis uses them (`mem` ignores them), except
    `fields`. -/
structure Flat (A : Type) where
  int  : A      -- the integers it may be (`bot`: none)
  tt   : Bool   -- may be `true`
  ff   : Bool   -- may be `false`
  unit : Bool   -- may be `()`
  list : Bool   -- may be a list
  fn   : Bool   -- may be a closure
  loc  : Bool   -- may be an array or a ref
  ctor : Bool   -- may be a constructor applied to an argument (an exception, ...)
  record : Bool := false -- may be a record
  /-- The allocation sites of the refs it may be. -/
  refs : List Nat := []
  /-- The allocation sites of the arrays it may be. -/
  arrs : List Nat := []
  /-- The constructors `C` of the values `C v` it may be. -/
  ctors : List Var := []
  /-- The elements of the lists it may be, if `list`. `none`: any elements. -/
  elem : Option (Flat A) := none
  /-- The lists it may be, element by element, if they all have this length: a tuple's
      components, for example. If `items` is `some ws`, `elem` contains each of `ws`. -/
  items : Option (List (Flat A)) := none
  /-- The arguments `v` of the values `C v`, for the constructors `C` of `ctors`. A
      constructor without an entry may have any argument. -/
  args : List (Var × Flat A) := []
  /-- The fields of the records it may be, if `record`: the `i`-th one describes the
      field `i`. `none`: any fields. -/
  fields : Option (List (Flat A)) := none
  /-- The lengths of the lists it may be (`bot` if it may be none). -/
  len : A
  deriving Inhabited

/-- The fields of the records a `Flat` may be (`Flat.fields`): `some ws`, the field `i` is
    described by `ws[i]`. `none`: any fields. -/
abbrev Fields (A : Type) := Option (List (Flat A))

namespace Flat

variable {A : Type} [NumDomain A]

/-- No value at all. -/
def bot : Flat A :=
  ⟨AbsDomain.bot, false, false, false, false, false, false, false, false, [], [], [], none, none,
   [], none, AbsDomain.bot⟩

/-- Any value. -/
def top : Flat A :=
  ⟨AbsDomain.top, true, true, true, true, true, true, true, true, [], [], [], none, none, [],
   none, AbsDomain.top⟩

def ofInt (i : A) : Flat A := { (bot : Flat A) with int := i }
/-- A boolean that may be `true` (`t`) or `false` (`f`). -/
def bools (t f : Bool) : Flat A := { (bot : Flat A) with tt := t, ff := f }
def unitV : Flat A := { (bot : Flat A) with unit := true }
/-- The lengths of any list: from 0. -/
def anyLen : A := (assumeLe (const 0) AbsDomain.top).2
/-- The lengths of the lists that aren't `[]`: from 1. -/
def consLen : A := (assumeLe (const 1) AbsDomain.top).2

def listV : Flat A := { (bot : Flat A) with list := true, len := anyLen }
def fnV : Flat A := { (bot : Flat A) with fn := true }
def ctorV : Flat A := { (bot : Flat A) with ctor := true }

/-- `join` without the parts of lists and of ADT values. -/
def joinBase (a b : Flat A) : Flat A :=
  ⟨AbsDomain.join a.int b.int, a.tt || b.tt, a.ff || b.ff, a.unit || b.unit,
   a.list || b.list, a.fn || b.fn, a.loc || b.loc, a.ctor || b.ctor, a.record || b.record,
   (a.refs ++ b.refs).eraseDups, (a.arrs ++ b.arrs).eraseDups, (a.ctors ++ b.ctors).eraseDups,
   none, none, [], none, AbsDomain.join a.len b.len⟩

/-
The functions on the parts are recursive. Lean accepts their recursion only if they take
`Flat` apart by its constructor, not with projections such as `a.elem`. The lemmas
`join_eq` and `leq_eq` give them with projections, for the proofs.
-/

mutual

/-- The values that `a` or `b` describe. -/
def join : Flat A → Flat A → Flat A
  | a@⟨_, _, _, _, la, _, _, xa, ra, _, _, ta, ea, ia, aa, fa, _⟩,
    b@⟨_, _, _, _, lb, _, _, xb, rb, _, _, tb, eb, ib, ab, fb, _⟩ =>
    { joinBase a b with
      elem := joinElem la lb ea eb, items := joinItems la lb ia ib,
      args := joinArgs xa xb ta tb aa ab, fields := joinItems ra rb fa fb }
termination_by structural a _ => a

/-- The elements of the lists of `a` or `b`, from whether they may be lists (`la`, `lb`)
    and their elements (`ea`, `eb`). -/
def joinElem : Bool → Bool → Option (Flat A) → Option (Flat A) → Option (Flat A)
  | true, true, some x, some y => some (join x y)
  | true, false, x, _ => x
  | false, true, _, y => y
  | _, _, _, _ => none
termination_by structural _ _ ea _ => ea

/-- The lists of `a` or `b` element by element: kept if both give them with the same
    length, or if only one of them may be a list. The fields of records are joined the
    same way, with `la` and `lb` saying whether `a` and `b` may be records. -/
def joinItems : Bool → Bool → Option (List (Flat A)) → Option (List (Flat A)) →
    Option (List (Flat A))
  | _, _, some xs, some ys => if xs.length == ys.length then some (joinList xs ys) else none
  | _, lb, some xs, none => if lb then none else some xs
  | la, _, none, some ys => if la then none else some ys
  | _, _, none, none => none
termination_by structural _ _ ia _ => ia

def joinList : List (Flat A) → List (Flat A) → List (Flat A)
  | x :: xs, y :: ys => join x y :: joinList xs ys
  | _, _ => []
termination_by structural xs _ => xs

/-- The arguments of the values `C v` of `a` or `b`, from whether they may be any
    value `C v` (`xa`, `xb`), their constructors (`ta`, `tb`) and their arguments (`aa`,
    `ab`). A constructor gets any argument if one side may have any argument for it. -/
def joinArgs (xa xb : Bool) (ta tb : List Var) :
    List (Var × Flat A) → List (Var × Flat A) → List (Var × Flat A)
  | (c, x) :: xs, ys =>
    let rest := joinArgs xa xb ta tb xs ys
    match ys.lookup c with
    | some y => (c, join x y) :: rest
    | none => if xb || tb.contains c then rest else (c, x) :: rest
  | [], ys => ys.filter fun (c, _) => !(xa || ta.contains c)
termination_by structural xs _ => xs

end

theorem join_eq (a b : Flat A) :
    a.join b = { joinBase a b with
      elem := joinElem a.list b.list a.elem b.elem, items := joinItems a.list b.list a.items b.items,
      args := joinArgs a.ctor b.ctor a.ctors b.ctors a.args b.args,
      fields := joinItems a.record b.record a.fields b.fields } := by
  cases a
  cases b
  rfl

/-- The sites or constructors of `xs` that `b` also has: those of `ys`, or all of
    them if `any` (`b` may be any array or ref, or any constructor applied to an argument). -/
def common [BEq α] (xs ys : List α) (any : Bool) : List α :=
  xs.filter fun x => any || ys.contains x

/-- The values that both `a` and `b` describe. For the parts of lists and of ADT
    values, those of `a` if it has some, else those of `b`: they contain those of the
    meet. -/
def meet (a b : Flat A) : Flat A :=
  ⟨AbsDomain.meet a.int b.int, a.tt && b.tt, a.ff && b.ff, a.unit && b.unit,
   a.list && b.list, a.fn && b.fn, a.loc && b.loc, a.ctor && b.ctor, a.record && b.record,
   common a.refs b.refs b.loc ++ common b.refs [] (a.loc && !b.loc),
   common a.arrs b.arrs b.loc ++ common b.arrs [] (a.loc && !b.loc),
   common a.ctors b.ctors b.ctor ++ common b.ctors [] (a.ctor && !b.ctor),
   if a.list && b.list then (a.elem <|> b.elem) else none,
   if a.list && b.list then (a.items <|> b.items) else none,
   if a.args.isEmpty then b.args else a.args,
   if a.record && b.record then (a.fields <|> b.fields) else none, AbsDomain.meet a.len b.len⟩

/-- `leq` without the parts of lists and of ADT values. -/
def leqBase (a b : Flat A) : Bool :=
  AbsDomain.leq a.int b.int && (!a.tt || b.tt) && (!a.ff || b.ff) && (!a.unit || b.unit) &&
  (!a.list || b.list) && (!a.fn || b.fn) && (!a.loc || b.loc) && (!a.ctor || b.ctor) &&
  (!a.record || b.record) &&
  (common a.refs b.refs b.loc).length == a.refs.length &&
  (common a.arrs b.arrs b.loc).length == a.arrs.length &&
  (common a.ctors b.ctors b.ctor).length == a.ctors.length

mutual

/-- `a` describes no more values than `b`. A site or a constructor of `a` must be in
    `b`, unless `b` may be any array or ref (`loc`), or any constructor (`ctor`). The
    parts of the lists, of the ADT values and of the records of `a` must be among those
    of `b`. -/
def leq : Flat A → Flat A → Bool
  | a@⟨_, _, _, _, la, _, _, _, ra, _, _, ta, ea, ia, aa, fa, na⟩,
    b@⟨_, _, _, _, _, _, _, _, _, _, _, _, eb, ib, ab, fb, nb⟩ =>
    leqBase a b && (!la || (AbsDomain.leq na nb && leqElem ea eb && leqItems ia ib)) &&
      leqArgs ab aa && (ta.all fun c => (aa.lookup c).isSome || (ab.lookup c).isNone) &&
      (!ra || leqItems fa fb)
termination_by structural a _ => a

def leqElem : Option (Flat A) → Option (Flat A) → Bool
  | _, none => true
  | some x, some y => leq x y
  | none, some _ => false
termination_by structural ea _ => ea

def leqItems : Option (List (Flat A)) → Option (List (Flat A)) → Bool
  | _, none => true
  | some xs, some ys => leqList xs ys
  | none, some _ => false
termination_by structural ia _ => ia

def leqList : List (Flat A) → List (Flat A) → Bool
  | x :: xs, y :: ys => leq x y && leqList xs ys
  | [], [] => true
  | _, _ => false
termination_by structural xs _ => xs

/-- Each argument of `aa` is in the argument of the same constructor in `ab`, if `ab`
    has one. -/
def leqArgs (ab : List (Var × Flat A)) : List (Var × Flat A) → Bool
  | (c, x) :: xs => (match ab.lookup c with | some y => leq x y | none => true) && leqArgs ab xs
  | [] => true
termination_by structural xs => xs

end

theorem leq_eq (a b : Flat A) :
    a.leq b = (leqBase a b &&
      (!a.list || (AbsDomain.leq a.len b.len && leqElem a.elem b.elem && leqItems a.items b.items)) &&
      leqArgs b.args a.args && (a.ctors.all fun c => (a.args.lookup c).isSome ||
        (b.args.lookup c).isNone) && (!a.record || leqItems a.fields b.fields)) := by
  cases a
  cases b
  rfl


mutual

/-- Concretisation: the values `a` describes. -/
def mem (a : Flat A) : Value → Prop
  | .int n => γ a.int n
  | .bool true => a.tt = true
  | .bool false => a.ff = true
  | .unit => a.unit = true
  | .nil | .cons _ _ => a.list = true
  | .clos .. => a.fn = true
  | .arr _ | .ref _ => a.loc = true
  | .ctor _ _ => a.ctor = true
  | .record vs => a.record = true ∧ memFields a.fields vs
termination_by structural v => v

/-- The fields `vs` of a record are described by `fs`: by any fields if `fs` is `none`,
    else `vs[i]` is in `ws[i]` for each `i`, where `fs = some ws`, and `vs` and `ws` have
    the same length. -/
def memFields : Fields A → List Value → Prop
  | none, _ => True
  | some [], [] => True
  | some (w :: ws), v :: vs => w.mem v ∧ memFields (some ws) vs
  | some _, _ => False
termination_by structural _ vs => vs

end

theorem not_mem_bot {v : Value} : ¬ (bot : Flat A).mem v := by
  intro h
  cases v
  case int n => exact bot_sound n h
  case bool b => cases b <;> simp [mem, bot] at h
  all_goals simp [mem, bot] at h

theorem mem_top (v : Value) : (top : Flat A).mem v := by
  cases v
  case int n => exact top_sound n
  case bool b => cases b <;> rfl
  case record vs => simp [mem, memFields, top]
  all_goals rfl

/-- The record of the fields `vs` is in `a` if `a` may be a record with any fields. -/
theorem mem_record_any {a : Flat A} {vs : List Value} (hr : a.record = true)
    (hf : a.fields = none) : a.mem (.record vs) := by
  simp [mem, memFields, hr, hf]

theorem memFields_length {ws : List (Flat A)} {vs : List Value}
    (h : memFields (some ws) vs) : ws.length = vs.length := by
  induction ws generalizing vs with
  | nil =>
    cases vs with
    | nil => rfl
    | cons _ _ => simp [memFields] at h
  | cons w ws ih =>
    cases vs with
    | nil => simp [memFields] at h
    | cons v vs =>
      simp only [memFields] at h
      simp [ih h.2]

/-- The field `i` of a record whose fields are described by `ws` is in `ws[i]`. -/
theorem memFields_get {ws : List (Flat A)} {vs : List Value} {i : Nat} {v : Value}
    (h : memFields (some ws) vs) (hv : vs[i]? = some v) : ∃ w, ws[i]? = some w ∧ w.mem v := by
  induction ws generalizing vs i with
  | nil =>
    cases vs with
    | nil => simp at hv
    | cons _ _ => simp [memFields] at h
  | cons w ws ih =>
    cases vs with
    | nil => simp at hv
    | cons v' vs =>
      simp only [memFields] at h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
        subst hv
        exact ⟨w, rfl, h.1⟩
      | succ i =>
        simp only [List.getElem?_cons_succ] at hv ⊢
        exact ih h.2 hv

/-- Replacing the field `i` by a value in `w` keeps the fields described, with `ws[i]`
    replaced by `w`. -/
theorem memFields_set {ws : List (Flat A)} {vs : List Value} {i : Nat} {w : Flat A}
    {v : Value} (h : memFields (some ws) vs) (hv : w.mem v) :
    memFields (some (ws.set i w)) (vs.set i v) := by
  induction ws generalizing vs i with
  | nil =>
    cases vs with
    | nil => simp [memFields]
    | cons _ _ => simp [memFields] at h
  | cons w' ws ih =>
    cases vs with
    | nil => simp [memFields] at h
    | cons v' vs =>
      simp only [memFields] at h
      cases i with
      | zero => exact ⟨hv, h.2⟩
      | succ i => exact ⟨h.1, ih h.2⟩

mutual

theorem mem_join_l {a b : Flat A} : {v : Value} → a.mem v → (a.join b).mem v
  | .int _, h => by
    rw [join_eq]
    exact join_sound_l h
  | .bool c, h => by
    rw [join_eq]
    cases c <;> simp_all [mem, joinBase]
  | .unit, h | .nil, h | .cons _ _, h | .clos .., h | .arr _, h | .ref _, h | .ctor _ _, h => by
    rw [join_eq]
    simp_all [mem, joinBase]
  | .record vs, h => by
    rw [join_eq]
    simp only [mem] at h ⊢
    obtain ⟨hr, hf⟩ := h
    refine ⟨by simp [joinBase, hr], ?_⟩
    -- the fields: those of `a` if `b` may not be a record
    cases hfa : a.fields with
    | none =>
      -- `a` may have any fields, so the join too
      cases b.fields <;> simp [joinItems, hr, memFields]
    | some xs =>
      rw [hfa] at hf
      cases hfb : b.fields with
      | none =>
        cases b.record
        case false => simpa [joinItems] using hf
        case true => simp [joinItems, memFields]
      | some ys =>
        simp only [joinItems]
        split
        next hl => exact fields_join_l hf (by simpa using hl)
        next => simp [memFields]

/-- The fields `vs` are described by `xs`, so they are by `xs` joined with `ys`. -/
theorem fields_join_l : {xs ys : List (Flat A)} → {vs : List Value} →
    memFields (some xs) vs → xs.length = ys.length → memFields (some (joinList xs ys)) vs
  | x :: xs, y :: ys, v :: vs, h, hl => by
    simp only [memFields, joinList] at h ⊢
    exact ⟨mem_join_l h.1, fields_join_l h.2 (by simpa using hl)⟩
  | [], [], [], _, _ => by simp [memFields, joinList]
  | [], _ :: _, _, _, hl | _ :: _, [], _, _, hl => by simp at hl
  | [], [], _ :: _, h, _ | _ :: _, _ :: _, [], h, _ => by simp [memFields] at h

end

mutual

theorem mem_join_r {a b : Flat A} : {v : Value} → b.mem v → (a.join b).mem v
  | .int _, h => by
    rw [join_eq]
    exact join_sound_r h
  | .bool c, h => by
    rw [join_eq]
    cases c <;> simp_all [mem, joinBase]
  | .unit, h | .nil, h | .cons _ _, h | .clos .., h | .arr _, h | .ref _, h | .ctor _ _, h => by
    rw [join_eq]
    simp_all [mem, joinBase]
  | .record vs, h => by
    rw [join_eq]
    simp only [mem] at h ⊢
    obtain ⟨hr, hf⟩ := h
    refine ⟨by simp [joinBase, hr], ?_⟩
    -- the fields: those of `b` if `a` may not be a record
    cases hfb : b.fields with
    | none =>
      -- `b` may have any fields, so the join too
      cases a.fields <;> simp [joinItems, hr, memFields]
    | some ys =>
      rw [hfb] at hf
      cases hfa : a.fields with
      | none =>
        cases a.record
        case false => simpa [joinItems] using hf
        case true => simp [joinItems, memFields]
      | some xs =>
        simp only [joinItems]
        split
        next hl => exact fields_join_r hf (by simpa using hl)
        next => simp [memFields]

/-- The fields `vs` are described by `ys`, so they are by `xs` joined with `ys`. -/
theorem fields_join_r : {xs ys : List (Flat A)} → {vs : List Value} →
    memFields (some ys) vs → xs.length = ys.length → memFields (some (joinList xs ys)) vs
  | x :: xs, y :: ys, v :: vs, h, hl => by
    simp only [memFields, joinList] at h ⊢
    exact ⟨mem_join_r h.1, fields_join_r h.2 (by simpa using hl)⟩
  | [], [], [], _, _ => by simp [memFields, joinList]
  | [], _ :: _, _, _, hl | _ :: _, [], _, _, hl => by simp at hl
  | [], [], _ :: _, h, _ | _ :: _, _ :: _, [], h, _ => by simp [memFields] at h

end

/-- `items` doesn't change the values that `a` describes. -/
theorem mem_items {a : Flat A} {is : Option (List (Flat A))} {v : Value} (h : a.mem v) :
    ({ a with items := is } : Flat A).mem v := by
  cases v
  case bool c => cases c <;> exact h
  all_goals exact h

/-- `a ≤ b` gives `a.int ≤ b.int`. -/
theorem leq_int {a b : Flat A} (hl : a.leq b = true) : AbsDomain.leq a.int b.int = true := by
  simp only [leq_eq, leqBase, Bool.and_eq_true] at hl
  simp_all

/-- `a ≤ b`, when `a` may be a record: `b` may be a record, with fields that describe
    those of `a`. -/
theorem leq_record {a b : Flat A} (hl : a.leq b = true) (hr : a.record = true) :
    b.record = true ∧ leqItems a.fields b.fields = true := by
  simp only [leq_eq, leqBase, hr, Bool.and_eq_true, Bool.not_true, Bool.false_or] at hl
  refine ⟨?_, hl.2⟩
  simp_all

mutual

theorem mem_leq {a b : Flat A} : {v : Value} → a.mem v → a.leq b = true → b.mem v
  | .int _, h, hl => leq_sound h (leq_int hl)
  | .bool c, h, hl => by
    simp only [leq_eq, leqBase, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hl
    cases c <;> simp_all [mem]
  | .unit, h, hl | .nil, h, hl | .cons _ _, h, hl | .clos .., h, hl | .arr _, h, hl
  | .ref _, h, hl | .ctor _ _, h, hl => by
    simp only [leq_eq, leqBase, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hl
    simp_all [mem]
  | .record vs, h, hl => by
    simp only [mem] at h ⊢
    obtain ⟨hr, hf⟩ := h
    obtain ⟨hbr, hfl⟩ := leq_record hl hr
    refine ⟨hbr, ?_⟩
    cases hfb : b.fields with
    | none => simp [memFields]
    | some ys =>
      cases hfa : a.fields with
      | none => simp [hfa, hfb, leqItems] at hfl
      | some xs =>
        rw [hfa, hfb] at hfl
        rw [hfa] at hf
        exact fields_leq hf hfl

/-- The fields `vs` are described by `xs`, so they are by `ys` if `xs ≤ ys`. -/
theorem fields_leq : {xs ys : List (Flat A)} → {vs : List Value} →
    memFields (some xs) vs → leqItems (some xs) (some ys) = true → memFields (some ys) vs
  | x :: xs, y :: ys, v :: vs, h, hl => by
    simp only [memFields] at h ⊢
    simp only [leqItems, leqList, Bool.and_eq_true] at hl
    exact ⟨mem_leq h.1 hl.1, fields_leq h.2 (by simpa [leqItems] using hl.2)⟩
  | [], [], [], _, _ => by simp [memFields]
  | [], _ :: _, _, _, hl | _ :: _, [], _, _, hl => by simp [leqItems, leqList] at hl
  | [], [], _ :: _, h, _ | _ :: _, _ :: _, [], h, _ => by simp [memFields] at h

end

/-- `a` describes no more values than `b`. -/
def sub (a b : Flat A) : Prop := ∀ v, a.mem v → b.mem v

theorem sub_refl (a : Flat A) : a.sub a := fun _ h => h

/-- `v` is a list whose elements are all in `e`. -/
def listMem (e : Flat A) : Value → Prop
  | .nil => True
  | .cons h t => e.mem h ∧ e.listMem t
  | _ => False

theorem listMem_mono {e e' : Flat A} (he : e.sub e') :
    (v : Value) → e.listMem v → e'.listMem v
  | .nil, _ => trivial
  | .cons h t, ⟨hh, ht⟩ => ⟨he h hh, listMem_mono he t ht⟩

theorem listMem_isList {e : Flat A} : (v : Value) → e.listMem v → v.isList = true
  | .nil, _ | .cons _ _, _ => rfl

/-- Each element of `as` does not describe more values than the one at the same
    place in `bs`, and the lists have the same length. -/
def subs : List (Flat A) → List (Flat A) → Prop
  | [], [] => True
  | a :: as, b :: bs => a.sub b ∧ subs as bs
  | _, _ => False

theorem subs_refl : (as : List (Flat A)) → subs as as
  | [] => trivial
  | a :: as => ⟨sub_refl a, subs_refl as⟩

/-- `leq` on each element, and the lists have the same length. -/
def leqs : List (Flat A) → List (Flat A) → Bool
  | [], [] => true
  | a :: as, b :: bs => a.leq b && leqs as bs
  | _, _ => false

/-- `as ≤ bs` and `bs ⊆ cs` give `as ⊆ cs`. -/
theorem subs_of_leqs : (as bs cs : List (Flat A)) → leqs as bs = true → subs bs cs →
    subs as cs
  | [], [], [], _, _ => trivial
  | a :: as, b :: bs, c :: cs, hl, hs => by
    simp only [leqs, Bool.and_eq_true] at hl
    exact ⟨fun v hv => hs.1 v (mem_leq hv hl.1), subs_of_leqs as bs cs hl.2 hs.2⟩
  | [], _ :: _, _, hl, _ | _ :: _, [], _, hl, _ => by simp [leqs] at hl
  | [], [], _ :: _, _, hs | _ :: _, _ :: _, [], _, hs => by simp [subs] at hs

/-- A comparison's result: `true` if it may hold, `false` if it may not. -/
theorem mem_bools {p : Bool × Bool} {P : Prop} [Decidable P]
    (h : (P → p.1 = true) ∧ (¬ P → p.2 = true)) :
    (bools p.1 p.2 : Flat A).mem (.bool (decide P)) := by
  by_cases hP : P
  · rw [decide_eq_true hP]
    exact h.1 hP
  · rw [decide_eq_false hP]
    exact h.2 hP

/-- `a` printed, with its parts down to `n` levels: `list of e (length l)` (without `l` if
    it is any length), `[a; b]` for lists of a known length, `(a, b)` for a tuple,
    `C x` for a constructor with its argument, and `{a; b}` for a record with known fields. -/
def str [ToString A] : Nat → Flat A → String
  | n, a =>
    if top.leq a then "⊤" else
    let sub (x : Flat A) : String := match n with
      | 0 => "..."
      | k + 1 => str k x
    -- the lengths, unless any length
    let length := if AbsDomain.leq anyLen a.len then "" else s!" (length {a.len})"
    let lists :=
      match a.list, a.items, a.elem with
      | false, _, _ => []
      | true, some ws, _ => [s!"[{"; ".intercalate (ws.map sub)}]"]
      | true, none, some e => [s!"list of {sub e}{length}"]
      | true, none, none => [s!"list{length}"]
    let tag (c : Var) : String :=
      match a.args.lookup c with
      -- a constructor without argument has the argument `()`
      | some x => if x.leq unitV then c.name else
        match c.name.startsWith "%", x.items with
        | true, some ws => s!"({", ".intercalate (ws.map sub)})"
        | _, _ => s!"{c} {sub x}"
      | none => c.name
    let parts :=
      (if AbsDomain.leq a.int AbsDomain.bot then [] else [toString a.int]) ++
      (match a.tt, a.ff with
        | true, true => ["bool"] | true, false => ["true"]
        | false, true => ["false"] | false, false => []) ++
      (if a.unit then ["()"] else []) ++ lists ++
      (if a.fn then ["fun"] else []) ++ (if a.loc then ["loc"] else []) ++
      (if a.ctor then ["ctor"] else []) ++
      (match a.record, a.fields with
        | false, _ => []
        | true, none => ["record"]
        | true, some ws => [s!"\{{"; ".intercalate (ws.map sub)}}"]) ++
      a.refs.map (s!"ref !{·}") ++ a.arrs.map (s!"array !{·}") ++ a.ctors.map tag
    if parts.isEmpty then "⊥" else " | ".intercalate parts

instance [ToString A] : ToString (Flat A) where
  toString := str 4

end Flat

/-! ## Function summaries -/

/-- What calling a closure gives. Called with an argument in `pre`, it returns:
    - if `rest` is empty, a value in `res`, and an error only if `fails` is `true`;
    - otherwise a closure (it is curried), whose summary is
      `⟨rest.head, rest.tail, res, fails⟩`. -/
structure Summary (A : Type) where
  pre : Flat A
  rest : List (Flat A)
  res : Flat A
  fails : Bool
  /-- The exceptions the call may raise, for the analysis of exceptions (see `aevalM`).
      With this analysis, `fails` says only whether the call may stop with an error that
      isn't an exception. The proofs don't use `raises`. -/
  raises : Flat A
  deriving Inhabited

/-- The closure `clos fs x b ρ` satisfies the summary `S`, when `S.rest` is empty. -/
def Sat [NumDomain A] (S : Summary A) (s : Group) (x : Var) (b : Expr)
    (ρ : Env) : Prop :=
  ∀ v w μ μ', S.pre.mem v → Eval (callEnv s x b ρ v) μ b (.ok w) μ' → S.res.mem w

/-- `Flat`, plus a summary that the closures it may be satisfy (`fn`: any closure),
    and a description of the elements of the lists it may be (`list`: any list).
    The lists described by `elems` may be `[]` only if `mayNil` is `true`. -/
structure AVal (A : Type) extends Flat A where
  sum : Option (Summary A)
  /-- More summaries that the closures of `sum` also satisfy: one per precondition of the
      parameter, after the first one. A call uses the first summary whose precondition
      contains the argument (`apply`). -/
  more : List (Summary A) := []
  elems : Option (Flat A) := none
  mayNil : Bool := true
  deriving Inhabited

namespace AVal

variable {A : Type} [NumDomain A]

def ofFlat (f : Flat A) : AVal A := { toFlat := f, sum := none }

def bot : AVal A := ofFlat Flat.bot
def top : AVal A := ofFlat Flat.top
def ofInt (i : A) : AVal A := ofFlat (Flat.ofInt i)
def bools (t f : Bool) : AVal A := ofFlat (Flat.bools t f)
def unitV : AVal A := ofFlat Flat.unitV
def listV : AVal A := ofFlat Flat.listV
/-- Any closure. -/
def fnV : AVal A := ofFlat Flat.fnV
def ctorV : AVal A := ofFlat Flat.ctorV
/-- The closures that satisfy `S`. -/
def summary (S : Summary A) : AVal A := { toFlat := Flat.bot, sum := some S }
/-- The lists whose elements are in `e`, and that may be `[]` only if `mayNil`. -/
def listOf (e : Flat A) (mayNil : Bool := true) : AVal A :=
  { toFlat := Flat.bot, sum := none, elems := some e, mayNil := mayNil }

/-- The lengths of the lists `a` describes, for the analysis that isn't proved yet:
    `toFlat.len`, which this analysis sets, or else what `elems` and `mayNil` say. -/
def lenI (a : AVal A) : A :=
  if a.elems.isSome && AbsDomain.leq a.toFlat.len AbsDomain.bot then
    if a.mayNil then Flat.anyLen else Flat.consLen
  else a.toFlat.len

/-- Forget the summary and the elements: "any closure" and "any list". -/
def flat (a : AVal A) : Flat A :=
  let elem := flatElem a
  { a.toFlat with
    fn := a.fn || a.sum.isSome, list := a.list || a.elems.isSome, elem, len := a.lenI }
where
  /-- The elements of the lists of `a`, for `Flat.elem`: those of `a.toFlat` and of
      `a.elems`. -/
  flatElem (a : AVal A) : Option (Flat A) :=
    match a.list, a.toFlat.elem, a.elems with
    | true, none, _ => none
    | true, some x, some e => some (x.join e)
    | true, some x, none => some x
    | false, _, e => e

/-- Summaries are kept when they have the same preconditions, forgotten otherwise.
    Elements are joined. The lists may be `[]` if those of `a` or of `b` may. -/
def join (a b : AVal A) : AVal A :=
  { joinSum a b with
    elems := Option.merge Flat.join a.elems b.elems,
    mayNil := (a.elems.isSome && a.mayNil) || (b.elems.isSome && b.mayNil),
    items := joinItems a b }
where
  /-- The lists of `a` and `b`, element by element (`Flat.items`): kept if `a` and `b`
      give them with the same length, or if only one of them may be a list. -/
  joinItems (a b : AVal A) : Option (List (Flat A)) :=
    match a.items, b.items with
    | some xs, some ys => if xs.length == ys.length then some (xs.zipWith Flat.join ys) else none
    | some xs, none => if b.list || b.elems.isSome then none else some xs
    | none, some ys => if a.list || a.elems.isSome then none else some ys
    | none, none => none
  joinSum (a b : AVal A) : AVal A :=
  match a.sum, b.sum with
  | some S, some T =>
    if S.pre.leq T.pre && T.pre.leq S.pre && Flat.leqs S.rest T.rest &&
        Flat.leqs T.rest S.rest then
      { toFlat := a.toFlat.join b.toFlat,
        sum := some ⟨S.pre, S.rest, S.res.join T.res, S.fails || T.fails,
          S.raises.join T.raises⟩ }
    else ofFlat (a.flat.join b.flat)
  | some S, none => { toFlat := a.toFlat.join b.toFlat, sum := some S }
  | none, s => { toFlat := a.toFlat.join b.toFlat, sum := s }

/-! ### Lists -/

/-- `h :: t`: the elements of `t`, and `h`. If `t` may be any list, any list. -/
def cons (h t : AVal A) : AVal A :=
  if t.list then listV
  else match t.elems with
    | some e => listOf (e.join h.flat) (mayNil := false)
    | none => bot   -- `t` is not a list: an error, no value

/-- `a` may be `[]`. -/
def mayBeNil (a : AVal A) : Bool := a.list || (a.elems.isSome && a.mayNil)

/-- The first elements of the lists `a` describes. -/
def heads (a : AVal A) : Flat A :=
  if a.list then Flat.top else a.elems.getD Flat.bot

/-- The tails of the lists `a` describes. If `a` may be any list, `top`: a `Value.cons`
    may have a tail that is not a list. -/
def tails (a : AVal A) : AVal A :=
  if a.list then top else (a.elems.map fun e => listOf e).getD bot

/-! ### Lists of a known length (for the analysis of tuples, see `aevalM`) -/

/-- The lists `[v₁; ...; vₙ]` where each `vᵢ` is in the `i`-th element of `ws`. -/
def itemsOf (ws : List (Flat A)) : AVal A :=
  { listOf (ws.foldl Flat.join Flat.bot) (mayNil := ws.isEmpty) with
    items := some ws, len := const ws.length }

/-- `h :: t`, element by element if `t` is known that way. If `t` may be any list, the
    lists whose elements are those of `t` (`Flat.elem`) and `h`. -/
def consI (h t : AVal A) : AVal A :=
  let len := add t.lenI (const 1)
  if t.list then
    match t.flat.elem with
    | some e => ofFlat { Flat.listV with elem := some (e.join h.flat), len }
    | none => ofFlat { Flat.listV with len }
  else { cons h t with items := t.items.map (h.flat :: ·), len }

/-- `mayBeNil`, using `items` if `a` has them, and the lengths of its lists (`lenI`). -/
def mayBeNilI (a : AVal A) : Bool :=
  match a.items with
  | some ws => ws.isEmpty
  | none => AbsDomain.leq (const 0) a.lenI

/-- `heads`, using `items` if `a` has them, and the elements of `a.toFlat` if it may be
    any list. -/
def headsI (a : AVal A) : Flat A :=
  match a.items with
  | some (w :: _) => w
  | some [] => Flat.bot
  | none =>
    -- only `[]`: no first element
    if AbsDomain.leq a.lenI (const 0) then Flat.bot
    else if a.list then
      (a.toFlat.elem.getD Flat.top).join (a.elems.getD Flat.bot)
    else a.heads

/-- `tails`, using `items` if `a` has them. The tails of lists are lists, with the same
    elements: `Eval` only builds a `::` whose tail is a list (`Semantics.lean`). -/
def tailsI (a : AVal A) : AVal A :=
  match a.items with
  | some (_ :: ws) => itemsOf ws
  | some [] => bot
  | none =>
    -- the lists that aren't `[]`, one element shorter
    let len := sub (AbsDomain.meet a.lenI Flat.consLen) (const 1)
    if a.list then
      { (ofFlat { Flat.listV with elem := a.toFlat.elem }).join
          ((a.elems.map (listOf ·)).getD bot) with len }
    else { a.tails with len }

instance [ToString A] : ToString (AVal A) where
  toString a :=
    let parts :=
      (if a.toFlat.leq Flat.bot then [] else [toString a.toFlat]) ++
      (match a.sum with
        | none => []
        | some S => (S :: a.more).map fun S =>
          s!"fun {" -> ".intercalate ((S.pre :: S.rest).map toString)} -> {S.res}") ++
      (match a.items, a.elems with
        | some ws, _ => [s!"[{"; ".intercalate (ws.map toString)}]"]
        | none, none => []
        | none, some e => [if a.mayNil then s!"list of {e}" else s!"non-empty list of {e}"])
    if parts.isEmpty then "⊥" else " | ".intercalate parts

end AVal

end Diva.AbsInt
