/-!
# Expressions of the core language (trusted)

Names (`Var`), operators (`BinOp`), expressions (`ExprOf`), and their free names.
-/

namespace Diva

/-- A name of the program, after the frontend (`Resolve`). The frontend gives each symbol
    of the program its own `id`: two `Var`s with the same `id` are the same symbol. So the
    passes after the frontend never look at scopes. `name` is the name in the source, for
    the messages and the files that DIVA writes. -/
structure Var where
  id : Nat
  name : String
  deriving DecidableEq, Hashable, Inhabited, Repr

/-- Compares the ids, then the names. The frontend gives one name to each id, so this is
    the same as comparing the ids. -/
instance : BEq Var := ⟨fun a b => a.id == b.id && a.name == b.name⟩

/-- `==` on two `Var`s written out: `simp` then computes it on numbers and strings. -/
@[simp] theorem Var.mk_beq_mk (i j : Nat) (n m : String) :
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
def wild : Var := ⟨0, "_"⟩

/-- `x` is a name that is never read: `Var.wild`, or a `_` of the source, such as the
    parameter of `f(void)` in C. Each `_` of the source has its own `Var`, so that the
    analysis gives each one its own hint. -/
def anonymous (x : Var) : Bool := x.name == wild.name

/-- The name of the checks of the `requires` at the start of a function's body:
    `let %requires = assert t in body` (`BindingOf.withRequires`). -/
def requires : Var := ⟨1, "%requires"⟩

/-- The name of the check that the C frontend adds to `a % b` (`Overflow.remMark`). -/
def rem : Var := ⟨2, "%rem"⟩

/-- The name that marks a copy of a function at a call (`Inline.copy`). -/
def call : Var := ⟨3, "%call"⟩

/-- The name of the result in an overflow check (`Overflow.wrap`). -/
def overflow : Var := ⟨4, "%r"⟩

/-- The result of a contract that DIVA makes, such as the empty contract. -/
def result : Var := ⟨5, "result"⟩

/-- The names above. The frontend gives the other names the ids from `firstId` on. -/
def reserved : List Var := [wild, requires, rem, call, overflow, result]

/-- The first id that the frontend gives to a name of the program. -/
def firstId : Nat := 6

end Var

/-- Binary operators. -/
inductive BinOp where
  | add | sub | mul | div | mod
  | eq | ne | lt | le | gt | ge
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

/-- `op` is a comparison: its result is a boolean. -/
def BinOp.isCmp : BinOp → Bool
  | .eq | .ne | .lt | .le | .gt | .ge => true
  | _ => false

/-- AST for the currently supported language (`doc/grammar.md` has the whole grammar,
    and says which commands support each rule). `α` is the type of the names: `String` in
    the frontends (`Src.Expr`), and `Var` after them (`Expr`).
```
e ::= n                                      -- natural number literal
    | true | false                           -- boolean literals
    | ()                                     -- unit literal
    | x                                      -- variable
    | e e                                    -- application (left-associative)
    | fun x -> e                             -- lambda
    | let x = e in e                         -- let binding
    | let [rec] f x = e in e                 -- [recursive] function
    | let rec f x = e and g y = e in e       -- mutually recursive functions
    | if e then e else e                     -- conditional
    | e op e                                 -- binary operator
    | [] | e :: e                            -- lists
    | match e with [] -> e | x :: xs -> e    -- list case match analysis
    | assert e                               -- runtime check
    | Array.make e e                         -- new array: length, initial value
    | e.(e) | e.(e) <- e                     -- array read and write
    | Array.length e                         -- array length
    | ref e | !e | e := e                    -- refs
    | for x = e to e do e done               -- loops, desugared to recursion
    | while e do e done
    | E | E e | raise e                      -- exceptions
    | try e with E x -> e | F -> e | k -> e  -- catch exceptions
```
-/
inductive ExprOf (α : Type) where
  | int   : Int → ExprOf α
  | bool  : Bool → ExprOf α
  | unit  : ExprOf α
  | var   : α → ExprOf α
  | app   : ExprOf α → ExprOf α → ExprOf α
  | lam   : α → ExprOf α → ExprOf α
  | letin : α → ExprOf α → ExprOf α → ExprOf α
  | letrec : α → α → ExprOf α → ExprOf α → ExprOf α
    -- `let rec f x = e1 in e2`. At the end of a chain of `letand`, the last function of
    -- the group.
  | letand : α → α → ExprOf α → ExprOf α → ExprOf α
    -- `let rec f x = e1 and REST`: the first function of a group of mutually recursive
    -- functions. `ExprOf.group` gives the group and the code after it.
  | ite   : ExprOf α → ExprOf α → ExprOf α → ExprOf α
  | binop : BinOp → ExprOf α → ExprOf α → ExprOf α
  | nil   : ExprOf α
  | cons  : ExprOf α → ExprOf α → ExprOf α
  | matchList : ExprOf α → ExprOf α → α → α → ExprOf α → ExprOf α
    -- `match e1 with [] -> e2 | s1 :: s2 -> e3`
  | assert : ExprOf α → ExprOf α
  | alloc : Nat → ExprOf α → ExprOf α → ExprOf α
    -- `Array.make n v`, the Nat is the id of the allocation site
  | get   : ExprOf α → ExprOf α → ExprOf α          -- `a.(i)`
  | set   : ExprOf α → ExprOf α → ExprOf α → ExprOf α   -- `a.(i) <- v`
  | len   : ExprOf α → ExprOf α                 -- `Array.length a`
  | listLen : ExprOf α → ExprOf α               -- `List.length l`
  | ref   : Nat → ExprOf α → ExprOf α
    -- `ref v`, the Nat is the id of the allocation site
  | deref : ExprOf α → ExprOf α                 -- `!r`
  | assign : ExprOf α → ExprOf α → ExprOf α         -- `r := v`
  | ctor  : String → ExprOf α → ExprOf α        -- `C v`: the constructor `C` applied to `v`
  | raise : ExprOf α → ExprOf α                 -- `raise e`
  | tryw  : ExprOf α → α → ExprOf α → ExprOf α
    -- `try e with k -> h`: catch any exception as `k`
  | ctorCase : ExprOf α → String → α → ExprOf α → ExprOf α → ExprOf α
    -- `match e1 with C x -> e2 | _ -> e3`: test the constructor of `e1`
  deriving Inhabited, BEq, DecidableEq

/-- An expression after the frontend: each name is a `Var`. -/
abbrev Expr := ExprOf Var

/-- A group of mutually recursive functions: the name, the parameter and the body of
    each one. -/
abbrev GroupOf (α : Type) := List (α × α × ExprOf α)

/-- A group after the frontend. -/
abbrev Group := GroupOf Var

/-- The group of functions that `e` starts, and the code after the group.
    - `letand f x b r` is `f`, then the group of `r`. Its code after the group is that
      of `r`.
    - `letrec f x b e` is the group `[(f, x, b)]`, and `e` comes after it.
    - Any other expression `e` is the empty group, and `e` comes after it.

    So `letand f x b e`, where `e` is neither `letand` nor `letrec`, is the group
    `[(f, x, b)]`, and `e` comes after it. -/
def ExprOf.group : ExprOf α → GroupOf α × ExprOf α
  | .letand f x b r =>
    let (gs, e) := r.group
    ((f, x, b) :: gs, e)
  | .letrec f x b e => ([(f, x, b)], e)
  | e => ([], e)

/-- Whether `e` is a `fun`. -/
def ExprOf.isLam : ExprOf α → Bool
  | .lam _ _ => true
  | _ => false

/-- `e` contains no call and doesn't have side effects on the store (no `Array.make`,
    `<-`, `ref` or `:=`). Such expressions can be optimized and replaced by their
    value. As in Lean, a pure expression may still fail (`1 / 0`, `assert`,
    `raise`). `mayFail` checks that separately. -/
def ExprOf.pure : ExprOf α → Bool
  | .int _ | .bool _ | .unit | .var _ | .nil | .lam _ _ => true
  | .app _ _ | .alloc .. | .set .. | .ref .. | .assign .. => false
  -- a group of functions: counted as not pure for now, which keeps the proofs simple
  | .letand .. => false
  | .letin _ a b | .binop _ a b | .cons a b | .get a b | .tryw a _ b => a.pure && b.pure
  | .letrec _ _ _ b | .assert b | .len b | .listLen b | .deref b | .ctor _ b
  | .raise b => b.pure
  | .ite c t e | .matchList c t _ _ e | .ctorCase c _ _ t e => c.pure && t.pure && e.pure

/-- The sub-expressions of `e`, in the order of the positions of `Loc`. -/
def ExprOf.kids : ExprOf α → List (ExprOf α)
  | .int _ | .bool _ | .unit | .var _ | .nil => []
  | .lam _ b | .assert b | .len b | .listLen b | .ref _ b | .deref b | .ctor _ b | .raise b =>
    [b]
  | .app a b | .letin _ a b | .letrec _ _ a b | .letand _ _ a b | .binop _ a b | .cons a b
  | .get a b | .assign a b | .alloc _ a b | .tryw a _ b => [a, b]
  | .ite a b c | .matchList a b _ _ c | .set a b c | .ctorCase a _ _ b c => [a, b, c]

/-- `e` as text. A name is written by `ToString`: a `Var` by its name in the source. -/
def ppExpr [ToString α] : ExprOf α → String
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
  | .ctor c .unit   => c
  | .ctor c v       => s!"({c} {ppExpr v})"
  | .raise e       => s!"(raise {ppExpr e})"
  | .tryw e k h     => s!"(try {ppExpr e} with {k} -> {ppExpr h})"
  | .ctorCase s c x h m =>
    s!"(match {ppExpr s} with {c} {x} -> {ppExpr h} | _ -> {ppExpr m})"
where
  /-- The rest `r` of a group `let rec f x = e and r`: ` and g y = e2 ... in e3)`. -/
  ppAnd : ExprOf α → String
    | .letand g y e r => s!" and {g} {y} = {ppExpr e}{ppAnd r}"
    | .letrec g y e e2 => s!" and {g} {y} = {ppExpr e} in {ppExpr e2})"
    | e => s!" in {ppExpr e})"

instance [ToString α] : Repr (ExprOf α) := ⟨fun e _ => Std.Format.text (ppExpr e)⟩

instance [ToString α] : ToString (ExprOf α) := ⟨ppExpr⟩

/-- `fun x₁ -> ... -> fun xₙ -> body`, for the parameters `xs = [x₁, ..., xₙ]`. So
    `fun x y -> e` is `fun x -> fun y -> e`. -/
@[simp] def lams : List α → ExprOf α → ExprOf α
  | [], body => body
  | x :: xs, body => .lam x (lams xs body)

/-- The parameters of a function after its first one, and its body after them:
    `fun y -> fun z -> e` gives `[y, z]` and `e`. -/
def splitLams : ExprOf α → List α × ExprOf α
  | .lam y e =>
    let (ys, e') := splitLams e
    (y :: ys, e')
  | e => ([], e)

/-- Putting the parameters back in front of the body gives `e` again. -/
theorem lams_splitLams (e : ExprOf α) : lams (splitLams e).1 (splitLams e).2 = e := by
  induction e with
  | lam y b ih => simp [splitLams, ih]
  | _ => rfl

/-- The free names of `e`: the names that `e` uses, minus the names in `bound` and the
    names that `e` binds. A name is bound by `fun`, `let`, `let rec`,
    `match ... with x :: xs`, `try ... with k` and `E x`. `bound` are the names
    bound by the expressions "above" `e`: in `fun y -> e`, `y` is in `bound`
    for `e`. -/
def freeNames [BEq α] (bound : List α) : ExprOf α → List α
  | .int _ | .bool _ | .unit | .nil => []
  | .var x => if bound.contains x then [] else [x]
  | .lam x b => freeNames (x :: bound) b
  | .letin x a b => freeNames bound a ++ freeNames (x :: bound) b
  | .letrec f x a b => freeNames (f :: x :: bound) a ++ freeNames (f :: bound) b
  -- the body `a` sees all the functions of the group. In `r`, each later function of the
  -- group is bound where it is defined.
  | .letand f x a r =>
    freeNames (x :: ((ExprOf.letand f x a r).group.1.map (·.1)) ++ bound) a ++
      freeNames (f :: bound) r
  | .matchList s n x xs c =>
    freeNames bound s ++ freeNames bound n ++ freeNames (x :: xs :: bound) c
  | .tryw a k h => freeNames bound a ++ freeNames (k :: bound) h
  | .ctorCase s _ x h m =>
    freeNames bound s ++ freeNames (x :: bound) h ++ freeNames bound m
  | .assert b | .len b | .listLen b | .ref _ b | .deref b | .ctor _ b | .raise b =>
    freeNames bound b
  | .app a b | .binop _ a b | .cons a b | .get a b | .assign a b | .alloc _ a b =>
    freeNames bound a ++ freeNames bound b
  | .ite a b c | .set a b c => freeNames bound a ++ freeNames bound b ++ freeNames bound c

/-- A name bound "above" `e` is not free in `e`: removing `x` from `bound` adds only
    `x` to the free names. -/
theorem mem_freeNames_cons [BEq α] [LawfulBEq α] {y x : α} (e : ExprOf α) :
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
  | _ =>
    intro bound
    simp only [freeNames, List.mem_append]
    -- `simp` already proves the cases with a single sub-expression
    try grind

/-- The names `P` bound above `e` are not free in `e`. -/
theorem mem_freeNames_append [BEq α] [LawfulBEq α] {y : α} (e : ExprOf α) :
    ∀ P B : List α, y ∈ freeNames (P ++ B) e ↔ y ∉ P ∧ y ∈ freeNames B e
  | [], B => by simp
  | p :: P, B => by
    rw [List.cons_append, mem_freeNames_cons, mem_freeNames_append e P B]
    simp only [List.mem_cons, not_or]
    grind

/-- A free name of the body of a function `(g, y, c)` of the group of `e` is its parameter
    `y`, a function of the group, or a free name of `e`. -/
theorem freeNames_group_body [BEq α] [LawfulBEq α] (e : ExprOf α) :
    ∀ m ∈ e.group.1, ∀ z ∈ freeNames [] m.2.2,
      z ∈ m.2.1 :: e.group.1.map (·.1) ∨ z ∈ freeNames [] e := by
  induction e with
  | letand f x a r _ ihr =>
    intro m hm z hz
    simp only [ExprOf.group, List.mem_cons] at hm
    rcases hm with rfl | hm
    · -- the body `a` of `f`
      by_cases hin : z ∈ x :: (ExprOf.letand f x a r).group.1.map (·.1)
      · exact .inl hin
      · right
        simp only [freeNames, List.mem_append]
        left
        rw [← List.append_nil (x :: _), List.cons_append, mem_freeNames_append]
        exact ⟨by simpa using hin, hz⟩
    · -- a body of a later function: free in `r`, or `f`
      rcases ihr m hm z hz with h | h
      · left
        simp only [ExprOf.group, List.map_cons, List.mem_cons] at h ⊢
        grind
      · by_cases hzf : z = f
        · left
          simp [ExprOf.group, hzf]
        · right
          simp only [freeNames, List.mem_append, mem_freeNames_cons]
          exact .inr ⟨hzf, h⟩
  | letrec g y c e2 =>
    intro m hm z hz
    simp only [ExprOf.group, List.mem_singleton] at hm
    subst hm
    by_cases hin : z = y ∨ z = g
    · left
      simp only [ExprOf.group, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil]
      grind
    · right
      simp only [freeNames, List.mem_append, mem_freeNames_cons]
      grind
  | _ =>
    intro m hm
    simp [ExprOf.group] at hm

/-- A free name of the code after the group of `e` is a function of the group, or a free
    name of `e`. -/
theorem freeNames_group_rest [BEq α] [LawfulBEq α] (e : ExprOf α) :
    ∀ z ∈ freeNames [] e.group.2, z ∈ e.group.1.map (·.1) ∨ z ∈ freeNames [] e := by
  induction e with
  | letand f x a r _ ihr =>
    intro z hz
    simp only [ExprOf.group] at hz
    rcases ihr z hz with h | h
    · left
      simp only [ExprOf.group, List.map_cons, List.mem_cons]
      exact .inr h
    · by_cases hzf : z = f
      · left
        simp [ExprOf.group, hzf]
      · right
        simp only [freeNames, List.mem_append, mem_freeNames_cons]
        exact .inr ⟨hzf, h⟩
  | letrec g y c e2 =>
    intro z hz
    simp only [ExprOf.group] at hz
    by_cases hzg : z = g
    · left
      simp [ExprOf.group, hzg]
    · right
      simp only [freeNames, List.mem_append, mem_freeNames_cons]
      exact .inr ⟨hzg, hz⟩
  | _ =>
    intro z hz
    exact .inr hz

end Diva
