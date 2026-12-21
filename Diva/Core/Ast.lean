/-!
# Expressions of the core language (trusted)

Names (`Var`), operators (`BinOp`), expressions (`Expr`), and their free names.
-/

namespace Diva

/-- A name of the program, after the frontend (`Resolve`). The frontend gives each symbol
    of the program its own `id`, from 0. The names that DIVA reserves (`Var.reserved`) have
    negative ids. Two `Var`s with the same `id` are the same symbol. So the
    passes after the frontend never look at scopes. `name` is the name in the source, for
    the messages and the files that DIVA writes. -/
structure Var where
  id : Int
  name : String
  deriving DecidableEq, Hashable, Inhabited, Repr

/-- Compares the ids, then the names. The frontend gives one name to each id, so this is
    the same as comparing the ids. -/
instance : BEq Var := ⟨fun a b => a.id == b.id && a.name == b.name⟩

/-- `==` on two `Var`s written out: `simp` then computes it on numbers and strings. -/
@[simp] theorem Var.mk_beq_mk (i j : Int) (n m : String) :
    (Var.mk i n == Var.mk j m) = (i == j && n == m) := rfl

instance : LawfulBEq Var where
  eq_of_beq {a b} h := by
    cases a
    cases b
    simp only [Var.mk_beq_mk, Bool.and_eq_true, beq_iff_eq] at h
    simp [h]
  rfl {a} := by
    cases a
    simp

instance : ToString Var := ⟨Var.name⟩

/-- The name `x` with its id, such as `x#3`: two names of the program have two texts. -/
def Var.text (x : Var) : String := s!"{x.name}#{x.id}"

namespace Var

/-- `_`: a name that is never read, such as the name of `let _ = e in ...` that a pass
    after the frontend adds. The frontend gives each `_` of the source its own `Var`. -/
def wild : Var := ⟨-1, "_"⟩

/-- `x` is a name that is never read: `Var.wild`, or a `_` of the source, such as the
    parameter of `f(void)` in C. Each `_` of the source has its own `Var`, so that the
    analysis gives each one its own hint. -/
def anonymous (x : Var) : Bool := x.name == wild.name

/-- The name of the checks of the `requires` at the start of a function's body:
    `let %requires = assert t in body` (`Binding.withRequires`). -/
def requires : Var := ⟨-2, "%requires"⟩

/-- The name of the check that the C frontend adds to `a % b` (`Overflow.remMark`). -/
def rem : Var := ⟨-3, "%rem"⟩

/-- The name that marks a copy of a function at a call (`Inline.copy`). -/
def call : Var := ⟨-4, "%call"⟩

/-- The name of the result in an overflow check (`Overflow.wrap`). -/
def overflow : Var := ⟨-5, "%r"⟩

/-- The result of a contract that DIVA makes, such as the empty contract. -/
def result : Var := ⟨-6, "result"⟩

/-- The name of the `let` of the check that the C frontend adds where a function that
    returns a value may end without `return`: `let %noReturn = assert false in ()`
    (`C.body`). -/
def noReturn : Var := ⟨-7, "%noReturn"⟩

/-- The name of the `let` of the check that the C frontend adds where a local declared
    without a value is read: `let %uninit = assert %set_x in x` (`C.Local.flag`). -/
def uninit : Var := ⟨-8, "%uninit"⟩

/-- The names above. Their ids are negative, so a new one doesn't change the ids of the
    names of the program, which start at `firstId`. -/
def reserved : List Var := [wild, requires, rem, call, overflow, result, noReturn, uninit]

/-- The first id that the frontend gives to a name of the program. -/
def firstId : Nat := 0

end Var

/-- Binary operators. -/
inductive BinOp where
  | add | sub | mul | div | mod
  | eq | ne | lt | le | gt | ge
  /-- Bit operations: `&`, `|`, `^`, `<<` and `>>`. -/
  | band | bor | bxor | shl | shr
  deriving Repr, DecidableEq, Inhabited

def ppBinOp : BinOp → String
  | .add => "+"
  | .sub => "-"
  | .mul => "*"
  | .div => "/"
  | .mod => "mod"
  | .eq  => "="
  | .ne  => "<>"
  | .lt  => "<"
  | .le  => "<="
  | .gt  => ">"
  | .ge  => ">="
  | .band => "land"
  | .bor => "lor"
  | .bxor => "lxor"
  | .shl => "lsl"
  | .shr => "asr"

/-- `op` is a comparison: its result is a boolean. -/
def BinOp.isCmp : BinOp → Bool
  | .eq | .ne | .lt | .le | .gt | .ge => true
  | _ => false

/-- Expressions of the core language. The frontends translate the source language
    (`doc/grammar.md`) into them. `α` is the type of the names: `String` in the
    frontends (`Src.Expr`), and `Var` after them. `Expr` alone is `Expr Var`. The other
    types with names, such as `Term` and `Item`, follow the same rule. -/
inductive Expr (α : Type := Var) where
  | int   : Int → Expr α
  | bool  : Bool → Expr α
  | unit  : Expr α
  | var   : α → Expr α
  | app   : Expr α → Expr α → Expr α           -- `f a`
  | lam   : α → Expr α → Expr α                  -- `fun x -> e`
  | letin : α → Expr α → Expr α → Expr α       -- `let x = e1 in e2`
  | letrec : α → α → Expr α → Expr α → Expr α
    -- `let rec f x = e1 in e2`. At the end of a chain of `letand`, the last function of
    -- the group.
  | letand : α → α → Expr α → Expr α → Expr α
    -- `let rec f x = e1 and REST`: the first function of a group of mutually recursive
    -- functions. `Expr.group` gives the group and the code after it.
  | ite   : Expr α → Expr α → Expr α → Expr α
  | binop : BinOp → Expr α → Expr α → Expr α
  | nil   : Expr α
  | cons  : Expr α → Expr α → Expr α
  | matchList : Expr α → Expr α → α → α → Expr α → Expr α
    -- `match e1 with [] -> e2 | s1 :: s2 -> e3`
  | assert : Expr α → Expr α
  | alloc : Nat → Expr α → Expr α → Expr α
    -- `Array.make n v`, the Nat is the id of the allocation site
  | get   : Expr α → Expr α → Expr α          -- `a.(i)`
  | set   : Expr α → Expr α → Expr α → Expr α   -- `a.(i) <- v`
  | len   : Expr α → Expr α                 -- `Array.length a`
  | listLen : Expr α → Expr α               -- `List.length l`
  | ref   : Nat → Expr α → Expr α
    -- `ref v`, the Nat is the id of the allocation site
  | deref : Expr α → Expr α                 -- `!r`
  | assign : Expr α → Expr α → Expr α         -- `r := v`
  | ctor  : α → Expr α → Expr α             -- `C v`: the constructor `C` applied to `v`
  | raise : Expr α → Expr α                 -- `raise e`
  | tryw  : Expr α → α → Expr α → Expr α
    -- `try e with k -> h`: catch any exception as `k`
  | ctorCase : Expr α → α → α → Expr α → Expr α → Expr α
    -- `match e1 with C x -> e2 | _ -> e3`: test the constructor of `e1`
  | record : List (Expr α) → Expr α
    -- `{e₀; ...; eₙ}`: the record of the values of `e₀ ... eₙ`, computed from left to right
  | field : Expr α → Nat → Expr α            -- `e.i`: the field `i` of the record `e`
  | setField : Expr α → Nat → Expr α → Expr α
    -- `{e with i = v}`: a copy of the record `e`, with the field `i` replaced by `v`
  deriving Inhabited, BEq

mutual
/-- Whether `a` and `b` are the same expression. Lean can't derive `DecidableEq` for
    `Expr`, because `record` holds a list of expressions: `beq_iff_eq` gives it. -/
def Expr.beq [DecidableEq α] (a b : Expr α) : Bool :=
  -- two different constructors give `false` here, without looking at the fields
  a.ctorIdx == b.ctorIdx && match a, b with
    | .int a, .int b | .bool a, .bool b | .var a, .var b => decide (a = b)
    | .unit, .unit | .nil, .nil => true
    | .app a b, .app a' b' | .cons a b, .cons a' b' | .get a b, .get a' b'
    | .assign a b, .assign a' b' => a.beq a' && b.beq b'
    | .lam x b, .lam x' b' | .ctor x b, .ctor x' b' => decide (x = x') && b.beq b'
    | .letin x a b, .letin x' a' b' => decide (x = x') && a.beq a' && b.beq b'
    | .tryw a x b, .tryw a' x' b' => a.beq a' && decide (x = x') && b.beq b'
    | .letrec f x a b, .letrec f' x' a' b' | .letand f x a b, .letand f' x' a' b' =>
      decide (f = f') && decide (x = x') && a.beq a' && b.beq b'
    | .ite a b c, .ite a' b' c' | .set a b c, .set a' b' c' =>
      a.beq a' && b.beq b' && c.beq c'
    | .binop op a b, .binop op' a' b' => decide (op = op') && a.beq a' && b.beq b'
    | .matchList s n x xs c, .matchList s' n' x' xs' c' =>
      s.beq s' && n.beq n' && decide (x = x') && decide (xs = xs') && c.beq c'
    | .assert a, .assert a' | .len a, .len a' | .listLen a, .listLen a'
    | .deref a, .deref a' | .raise a, .raise a' => a.beq a'
    | .record fs, .record fs' => Expr.beqList fs fs'
    | .alloc k a b, .alloc k' a' b' => decide (k = k') && a.beq a' && b.beq b'
    | .ref k a, .ref k' a' => decide (k = k') && a.beq a'
    | .field a k, .field a' k' => a.beq a' && decide (k = k')
    | .ctorCase s c x h m, .ctorCase s' c' x' h' m' =>
      s.beq s' && decide (c = c') && decide (x = x') && h.beq h' && m.beq m'
    | .setField a i v, .setField a' i' v' => a.beq a' && decide (i = i') && v.beq v'
    | _, _ => false

/-- Whether the lists `as` and `bs` have the same expressions. -/
def Expr.beqList [DecidableEq α] : List (Expr α) → List (Expr α) → Bool
  | [], [] => true
  | a :: as, b :: bs => a.beq b && Expr.beqList as bs
  | _, _ => false
end

/-- Induction on `Expr`. `record fs` holds if each field of `fs` holds. `induction e`
    uses it: Lean's `induction` doesn't take `Expr` itself, because `record` holds a
    list of expressions. -/
@[induction_eliminator]
theorem Expr.ind {motive : Expr α → Prop}
    (int : ∀ n, motive (.int n)) (bool : ∀ b, motive (.bool b)) (unit : motive .unit)
    (var : ∀ x, motive (.var x))
    (app : ∀ a b, motive a → motive b → motive (.app a b))
    (lam : ∀ x b, motive b → motive (.lam x b))
    (letin : ∀ x a b, motive a → motive b → motive (.letin x a b))
    (letrec : ∀ f x a b, motive a → motive b → motive (.letrec f x a b))
    (letand : ∀ f x a b, motive a → motive b → motive (.letand f x a b))
    (ite : ∀ c t e, motive c → motive t → motive e → motive (.ite c t e))
    (binop : ∀ op a b, motive a → motive b → motive (.binop op a b))
    (nil : motive .nil)
    (cons : ∀ a b, motive a → motive b → motive (.cons a b))
    (matchList : ∀ s n x xs c, motive s → motive n → motive c →
      motive (.matchList s n x xs c))
    (assert : ∀ b, motive b → motive (.assert b))
    (alloc : ∀ k n v, motive n → motive v → motive (.alloc k n v))
    (get : ∀ a i, motive a → motive i → motive (.get a i))
    (set : ∀ a i v, motive a → motive i → motive v → motive (.set a i v))
    (len : ∀ a, motive a → motive (.len a))
    (listLen : ∀ a, motive a → motive (.listLen a))
    (ref : ∀ k v, motive v → motive (.ref k v))
    (deref : ∀ r, motive r → motive (.deref r))
    (assign : ∀ r v, motive r → motive v → motive (.assign r v))
    (ctor : ∀ c v, motive v → motive (.ctor c v))
    (raise : ∀ b, motive b → motive (.raise b))
    (tryw : ∀ a k h, motive a → motive h → motive (.tryw a k h))
    (ctorCase : ∀ s c x h m, motive s → motive h → motive m → motive (.ctorCase s c x h m))
    (record : ∀ fs, (∀ f ∈ fs, motive f) → motive (.record fs))
    (field : ∀ b i, motive b → motive (.field b i))
    (setField : ∀ a i v, motive a → motive v → motive (.setField a i v))
    (e : Expr α) : motive e :=
  @Expr.rec α motive (fun fs => ∀ f ∈ fs, motive f) int bool unit var app lam letin letrec
    letand ite binop nil cons matchList assert alloc get set len listLen ref deref assign
    ctor raise tryw ctorCase record field setField
    (fun _ h => absurd h List.not_mem_nil)
    (fun f _ hf hfs g hg => by
      cases hg with
      | head => exact hf
      | tail _ h => exact hfs g h)
    e

/-- `beqList` is equality on lists, when `beq` is equality on their elements. -/
theorem Expr.beqList_iff_eq [DecidableEq α] {fs : List (Expr α)}
    (h : ∀ f ∈ fs, ∀ g, f.beq g = true ↔ f = g) :
    ∀ gs, Expr.beqList fs gs = true ↔ fs = gs := by
  induction fs with
  | nil => intro gs; cases gs <;> simp [Expr.beqList]
  | cons f fs ih =>
    intro gs
    cases gs with
    | nil => simp [Expr.beqList]
    | cons g gs =>
      have hf := h f (by simp) g
      have hfs := ih (fun f' hf' => h f' (by simp [hf'])) gs
      simp [Expr.beqList, hf, hfs]

/-- `beq` is equality. -/
theorem Expr.beq_iff_eq [DecidableEq α] {a : Expr α} : ∀ {b}, a.beq b = true ↔ a = b := by
  induction a with
  | record fs ih =>
    intro b
    constructor
    · intro h
      unfold Expr.beq at h
      rw [Bool.and_eq_true] at h
      obtain ⟨hi, hf⟩ := h
      -- another constructor has another index
      cases b <;> simp [Expr.ctorIdx] at hi
      simpa [Expr.beqList_iff_eq ih] using hf
    · rintro rfl
      simp [Expr.beq, Expr.beqList_iff_eq ih]
  | _ =>
    intro b
    constructor
    · intro h
      unfold Expr.beq at h
      rw [Bool.and_eq_true] at h
      obtain ⟨hi, hf⟩ := h
      -- another constructor has another index: only the same constructor is left
      cases b <;> simp [Expr.ctorIdx] at hi <;> simp_all [and_assoc]
    · rintro rfl
      simp_all [Expr.beq]

instance [DecidableEq α] : DecidableEq (Expr α) :=
  fun _ _ => decidable_of_iff _ Expr.beq_iff_eq

/-- The list `f₀ :: ... :: fₙ :: []` of the expressions `fs`. `record fs` gives the record
    of its values. -/
@[simp] def Expr.ofList : List (Expr α) → Expr α
  | [] => .nil
  | f :: fs => .cons f (Expr.ofList fs)

/-- A group of mutually recursive functions: the name, the parameter and the body of
    each one. -/
abbrev Group (α : Type := Var) := List (α × α × Expr α)

/-- The group of functions that `e` starts, and the code after the group. Each `letand`
    at the head of `e`, and the `letrec` that ends them, adds its function. -/
def Expr.group : Expr α → Group α × Expr α
  | .letand f x b r =>
    let (gs, e) := r.group
    ((f, x, b) :: gs, e)
  | .letrec f x b e => ([(f, x, b)], e)
  | e => ([], e)

/-- Whether `e` is a `fun`. -/
def Expr.isLam : Expr α → Bool
  | .lam _ _ => true
  | _ => false

/-- `e` contains no call and doesn't have side effects on the store (no `Array.make`,
    `<-`, `ref` or `:=`). Such expressions can be optimized and replaced by their
    value. As in Lean, a pure expression may still fail (`1 / 0`, `assert`,
    `raise`). `mayFail` checks that separately. -/
def Expr.pure : Expr α → Bool
  | .int _ | .bool _ | .unit | .var _ | .nil | .lam _ _ => true
  | .app _ _ | .alloc .. | .set .. | .ref .. | .assign .. => false
  -- a group of functions: counted as not pure for now, which keeps the proofs simple
  | .letand .. => false
  | .letin _ a b | .binop _ a b | .cons a b | .get a b | .tryw a _ b => a.pure && b.pure
  | .letrec _ _ _ b | .assert b | .len b | .listLen b | .deref b | .ctor _ b
  | .raise b | .field b _ => b.pure
  | .setField a _ b => a.pure && b.pure
  | .ite c t e | .matchList c t _ _ e | .ctorCase c _ _ t e => c.pure && t.pure && e.pure
  | .record fs => fields fs
where
  /-- Each expression of `fs` is pure. -/
  fields : List (Expr α) → Bool
    | [] => true
    | f :: fs => f.pure && fields fs

/-- The sub-expressions of `e`, in the order of the positions of `Loc`. -/
def Expr.kids : Expr α → List (Expr α)
  | .int _ | .bool _ | .unit | .var _ | .nil => []
  | .lam _ b | .assert b | .len b | .listLen b | .ref _ b | .deref b | .ctor _ b | .raise b
  | .field b _ => [b]
  | .setField a _ b
  | .app a b | .letin _ a b | .letrec _ _ a b | .letand _ _ a b | .binop _ a b | .cons a b
  | .get a b | .assign a b | .alloc _ a b | .tryw a _ b => [a, b]
  | .ite a b c | .matchList a b _ _ c | .set a b c | .ctorCase a _ _ b c => [a, b, c]
  | .record fs => fs

/-- `e` as text. A name is written by `ToString`: a `Var` by its name in the source. -/
def ppExpr [ToString α] : Expr α → String
  | .int n         => toString n
  | .bool b        => toString b
  | .unit          => "()"
  | .var x         => toString x
  | .binop op a b  => s!"({ppExpr a} {ppBinOp op} {ppExpr b})"
  | .app f a       => s!"({ppExpr f} {ppExpr a})"
  | .lam x body    => s!"(fun {x} -> {ppExpr body})"
  | .letin x e1 e2 => s!"(let {x} = {ppExpr e1} in {ppExpr e2})"
  | .letrec f x e1 e2 => s!"(let rec {f} {x} = {ppExpr e1} in {ppExpr e2})"
  | .letand f x e1 r => s!"(let rec {f} {x} = {ppExpr e1}{ppAnd r}"
  | .ite c t e     => s!"(if {ppExpr c} then {ppExpr t} else {ppExpr e})"
  | .nil           => "[]"
  | .cons a b      => s!"({ppExpr a} :: {ppExpr b})"
  | .matchList s n x xs c =>
    s!"(match {ppExpr s} with [] -> {ppExpr n} | {x} :: {xs} -> {ppExpr c})"
  | .assert c      => s!"(assert {ppExpr c})"
  | .alloc _ n v   => s!"(Array.make {ppExpr n} {ppExpr v})"
  | .get a i       => s!"{ppExpr a}.({ppExpr i})"
  | .set a i v     => s!"({ppExpr a}.({ppExpr i}) <- {ppExpr v})"
  | .len a         => s!"(Array.length {ppExpr a})"
  | .listLen a     => s!"(List.length {ppExpr a})"
  | .ref _ v       => s!"(ref {ppExpr v})"
  | .deref r       => s!"!{ppExpr r}"
  | .assign r v    => s!"({ppExpr r} := {ppExpr v})"
  | .ctor c .unit   => toString c
  | .ctor c v       => s!"({c} {ppExpr v})"
  | .raise e       => s!"(raise {ppExpr e})"
  | .tryw e k h     => s!"(try {ppExpr e} with {k} -> {ppExpr h})"
  | .ctorCase s c x h m =>
    s!"(match {ppExpr s} with {c} {x} -> {ppExpr h} | _ -> {ppExpr m})"
  | .field e i     => s!"{ppExpr e}.{i}"
  | .setField e i v => "{" ++ s!"{ppExpr e} with {i} = {ppExpr v}" ++ "}"
  | .record fs    => "{" ++ "; ".intercalate (ppFields fs) ++ "}"
where
  /-- The rest `r` of a group `let rec f x = e and r`: ` and g y = e2 ... in e3)`. -/
  ppAnd : Expr α → String
    | .letand g y e r => s!" and {g} {y} = {ppExpr e}{ppAnd r}"
    | .letrec g y e e2 => s!" and {g} {y} = {ppExpr e} in {ppExpr e2})"
    | e => s!" in {ppExpr e})"
  /-- The fields `fs` of a record as text. -/
  ppFields : List (Expr α) → List String
    | [] => []
    | f :: fs => ppExpr f :: ppFields fs

instance [ToString α] : Repr (Expr α) := ⟨fun e _ => Std.Format.text (ppExpr e)⟩

instance [ToString α] : ToString (Expr α) := ⟨ppExpr⟩

/-- `fun x₁ -> ... -> fun xₙ -> body`, for the parameters `xs = [x₁, ..., xₙ]`. So
    `fun x y -> e` is `fun x -> fun y -> e`. -/
@[simp] def lams : List α → Expr α → Expr α
  | [], body => body
  | x :: xs, body => .lam x (lams xs body)

/-- The parameters of a function after its first one, and its body after them:
    `fun y -> fun z -> e` gives `[y, z]` and `e`. -/
def splitLams : Expr α → List α × Expr α
  | .lam y e =>
    let (ys, e') := splitLams e
    (y :: ys, e')
  | e => ([], e)

/-- Putting the parameters back in front of the body gives `e` again. -/
theorem lams_splitLams (e : Expr α) : lams (splitLams e).1 (splitLams e).2 = e := by
  induction e with
  | lam y b ih => simp [splitLams, ih]
  | _ => rfl

/-- The free names of `e`: the names that `e` uses, minus the names in `bound` and the
    names that `e` binds. A name is bound by `fun`, `let`, `let rec`,
    `match ... with x :: xs`, `try ... with k` and `E x`. `bound` are the names
    bound by the expressions "above" `e`: in `fun y -> e`, `y` is in `bound`
    for `e`. -/
def freeNames [BEq α] (bound : List α) : Expr α → List α
  | .int _ | .bool _ | .unit | .nil => []
  | .var x => if bound.contains x then [] else [x]
  | .lam x b => freeNames (x :: bound) b
  | .letin x a b => freeNames bound a ++ freeNames (x :: bound) b
  | .letrec f x a b => freeNames (f :: x :: bound) a ++ freeNames (f :: bound) b
  -- the body `a` sees all the functions of the group. In `r`, each later function of the
  -- group is bound where it is defined.
  | .letand f x a r =>
    freeNames (x :: ((Expr.letand f x a r).group.1.map (·.1)) ++ bound) a ++
      freeNames (f :: bound) r
  | .matchList s n x xs c =>
    freeNames bound s ++ freeNames bound n ++ freeNames (x :: xs :: bound) c
  | .tryw a k h => freeNames bound a ++ freeNames (k :: bound) h
  | .ctorCase s _ x h m =>
    freeNames bound s ++ freeNames (x :: bound) h ++ freeNames bound m
  | .assert b | .len b | .listLen b | .ref _ b | .deref b | .ctor _ b | .raise b
  | .field b _ => freeNames bound b
  | .setField a _ b
  | .app a b | .binop _ a b | .cons a b | .get a b | .assign a b | .alloc _ a b =>
    freeNames bound a ++ freeNames bound b
  | .ite a b c | .set a b c => freeNames bound a ++ freeNames bound b ++ freeNames bound c
  | .record fs => fields bound fs
where
  /-- The free names of the fields `fs` of a record. -/
  fields (bound : List α) : List (Expr α) → List α
    | [] => []
    | f :: fs => freeNames bound f ++ fields bound fs

/-- The list `Expr.ofList fs` is pure exactly when the record `record fs` is. -/
theorem pure_ofList : ∀ fs : List (Expr α), (Expr.ofList fs).pure = (Expr.record fs).pure
  | [] => by simp [Expr.pure, Expr.pure.fields]
  | f :: fs => by simp [Expr.pure, Expr.pure.fields, pure_ofList fs]

/-- The free names of the list `Expr.ofList fs` are those of the record `record fs`. -/
theorem freeNames_ofList [BEq α] (bound : List α) :
    ∀ fs : List (Expr α), freeNames bound (Expr.ofList fs) = freeNames bound (.record fs)
  | [] => by simp [freeNames, freeNames.fields]
  | f :: fs => by simp [freeNames, freeNames.fields, freeNames_ofList bound fs]

/-- A name bound "above" `e` is not free in `e`: removing `x` from `bound` adds only
    `x` to the free names. -/
theorem mem_freeNames_cons [BEq α] [LawfulBEq α] {y x : α} (e : Expr α) :
    ∀ bound : List α, y ∈ freeNames (x :: bound) e ↔ y ≠ x ∧ y ∈ freeNames bound e := by
  induction e generalizing x with
  | var z =>
    intro bound
    simp only [freeNames, List.contains_cons]
    grind
  | letand g z a r iha ihr =>
    -- `x` after other names `P`: the names of the group
    have hmid : ∀ P B, y ∈ freeNames (P ++ x :: B) a ↔ y ≠ x ∧ y ∈ freeNames (P ++ B) a := by
      intro P
      induction P with
      | nil => intro B; exact iha B
      | cons p P ihP =>
        intro B
        simp only [List.cons_append, iha, ihP]
        grind
    intro bound
    simp only [freeNames, List.mem_append, hmid, ihr]
    grind
  | record fs ih =>
    intro bound
    simp only [freeNames]
    induction fs with
    | nil => simp [freeNames.fields]
    | cons f fs ihfs =>
      have hf := ih f (by simp) (x := x) bound
      have hfs := ihfs fun g hg => ih g (by simp [hg])
      simp only [freeNames.fields, List.mem_append, hf, hfs]
      grind
  | _ =>
    intro bound
    simp only [freeNames, List.mem_append]
    -- `simp` already proves the cases with a single sub-expression
    try grind

/-- The names `P` bound above `e` are not free in `e`. -/
theorem mem_freeNames_append [BEq α] [LawfulBEq α] {y : α} (e : Expr α) :
    ∀ P B : List α, y ∈ freeNames (P ++ B) e ↔ y ∉ P ∧ y ∈ freeNames B e
  | [], B => by simp
  | p :: P, B => by
    rw [List.cons_append, mem_freeNames_cons, mem_freeNames_append e P B]
    simp only [List.mem_cons, not_or]
    grind

/-- A free name of the body of a function `(g, y, c)` of the group of `e` is its parameter
    `y`, a function of the group, or a free name of `e`. -/
theorem freeNames_group_body [BEq α] [LawfulBEq α] (e : Expr α) :
    ∀ m ∈ e.group.1, ∀ z ∈ freeNames [] m.2.2,
      z ∈ m.2.1 :: e.group.1.map (·.1) ∨ z ∈ freeNames [] e := by
  induction e with
  | letand f x a r _ ihr =>
    intro m hm z hz
    simp only [Expr.group, List.mem_cons] at hm
    rcases hm with rfl | hm
    · -- the body `a` of `f`
      by_cases hin : z ∈ x :: (Expr.letand f x a r).group.1.map (·.1)
      · exact .inl hin
      · right
        simp only [freeNames, List.mem_append]
        left
        rw [← List.append_nil (x :: _), List.cons_append, mem_freeNames_append]
        exact ⟨by simpa using hin, hz⟩
    · -- a body of a later function: free in `r`, or `f`
      rcases ihr m hm z hz with h | h
      · left
        simp only [Expr.group, List.map_cons, List.mem_cons] at h ⊢
        grind
      · by_cases hzf : z = f
        · left
          simp [Expr.group, hzf]
        · right
          simp only [freeNames, List.mem_append, mem_freeNames_cons]
          exact .inr ⟨hzf, h⟩
  | letrec g y c e2 =>
    intro m hm z hz
    simp only [Expr.group, List.mem_singleton] at hm
    subst hm
    by_cases hin : z = y ∨ z = g
    · left
      simp only [Expr.group, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil]
      grind
    · right
      simp only [freeNames, List.mem_append, mem_freeNames_cons]
      grind
  | _ =>
    intro m hm
    simp [Expr.group] at hm

/-- A free name of the code after the group of `e` is a function of the group, or a free
    name of `e`. -/
theorem freeNames_group_rest [BEq α] [LawfulBEq α] (e : Expr α) :
    ∀ z ∈ freeNames [] e.group.2, z ∈ e.group.1.map (·.1) ∨ z ∈ freeNames [] e := by
  induction e with
  | letand f x a r _ ihr =>
    intro z hz
    simp only [Expr.group] at hz
    rcases ihr z hz with h | h
    · left
      simp only [Expr.group, List.map_cons, List.mem_cons]
      exact .inr h
    · by_cases hzf : z = f
      · left
        simp [Expr.group, hzf]
      · right
        simp only [freeNames, List.mem_append, mem_freeNames_cons]
        exact .inr ⟨hzf, h⟩
  | letrec g y c e2 =>
    intro z hz
    simp only [Expr.group] at hz
    by_cases hzg : z = g
    · left
      simp [Expr.group, hzg]
    · right
      simp only [freeNames, List.mem_append, mem_freeNames_cons]
      exact .inr ⟨hzg, hz⟩
  | _ =>
    intro z hz
    exact .inr hz

end Diva
