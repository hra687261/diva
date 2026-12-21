import Diva.Core.Semantics
import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.Assert
import Lean.Elab.Tactic.ElabTerm

/-!
# Tactics for the proofs that `diva prove` writes (untrusted)

The goals of these proofs are formulas of `Vc` as Lean propositions (`kernel_show`).
`split_omega` proves them: it introduces the hypotheses, splits the goal, and runs `omega`.
The `simp` lemmas here help it on divisions, stores and values.
-/

namespace Diva

/-! The cases of `BinOp.denote`, one lemma each. `simp` with `BinOp.denote` itself goes
through its `match` at each try, which is slow on large proof obligations. -/

section
variable (x y : Int) (a b : Bool)
@[simp] theorem BinOp.denote_add : BinOp.add.denote (.int x) (.int y) = .ok (.int (x + y)) := rfl
@[simp] theorem BinOp.denote_sub : BinOp.sub.denote (.int x) (.int y) = .ok (.int (x - y)) := rfl
@[simp] theorem BinOp.denote_mul : BinOp.mul.denote (.int x) (.int y) = .ok (.int (x * y)) := rfl
@[simp] theorem BinOp.denote_div : BinOp.div.denote (.int x) (.int y) =
    if y = 0 then .err .divZero else .ok (.int (x.tdiv y)) := rfl
@[simp] theorem BinOp.denote_mod : BinOp.mod.denote (.int x) (.int y) =
    if y = 0 then .err .divZero else .ok (.int (x.tmod y)) := rfl
@[simp] theorem BinOp.denote_eq : BinOp.eq.denote (.int x) (.int y) = .ok (.bool (x == y)) := rfl
@[simp] theorem BinOp.denote_ne : BinOp.ne.denote (.int x) (.int y) = .ok (.bool (x != y)) := rfl
@[simp] theorem BinOp.denote_lt : BinOp.lt.denote (.int x) (.int y) = .ok (.bool (x < y)) := rfl
@[simp] theorem BinOp.denote_le : BinOp.le.denote (.int x) (.int y) = .ok (.bool (x ≤ y)) := rfl
@[simp] theorem BinOp.denote_gt : BinOp.gt.denote (.int x) (.int y) = .ok (.bool (x > y)) := rfl
@[simp] theorem BinOp.denote_ge : BinOp.ge.denote (.int x) (.int y) = .ok (.bool (x ≥ y)) := rfl
@[simp] theorem BinOp.denote_eq_bool : BinOp.eq.denote (.bool a) (.bool b) = .ok (.bool (a == b)) := rfl
@[simp] theorem BinOp.denote_ne_bool : BinOp.ne.denote (.bool a) (.bool b) = .ok (.bool (a != b)) := rfl
@[simp] theorem BinOp.denote_eq_unit : BinOp.eq.denote .unit .unit = .ok (.bool true) := rfl
@[simp] theorem BinOp.denote_ne_unit : BinOp.ne.denote .unit .unit = .ok (.bool false) := rfl
end

/-- `if c then .err k else .ok v` is `.ok w` exactly when `c` is false and `v = w`.
    `BinOp.denote .div` is `if y = 0 then .err .divZero else .ok ...`, so with this
    lemma `simp` turns "the division gives a value" into "the divisor isn't `0`". -/
@[simp] theorem ite_err_eq_ok {c : Prop} [Decidable c] {k : Err} {v w : Value} :
    ((if c then Outcome.err k else Outcome.ok v) = Outcome.ok w) ↔ (¬ c ∧ v = w) := by
  by_cases hc : c
  case pos => simp [hc]
  case neg => simp [hc]

/-- `∃ v, (P ∧ a = v) ∧ Q v` is `P ∧ Q a`. A division gives this shape after `simp`:
    `P` says that the divisor isn't `0` (`ite_err_eq_ok`), and `a` is the quotient.
    `simp` can't remove `v` by itself, because `a = v` is inside a conjunction. -/
@[simp] theorem exists_and_eq_and {α : Type} {P : Prop} {a : α} {Q : α → Prop} :
    (∃ v, (P ∧ a = v) ∧ Q v) ↔ P ∧ Q a := by
  constructor
  case mp =>
    intro h
    obtain ⟨v, ⟨hp, hv⟩, hq⟩ := h
    subst hv
    exact ⟨hp, hq⟩
  case mpr =>
    intro h
    exact ⟨a, ⟨h.1, rfl⟩, h.2⟩

/-- `∀ v m, v = .int m → p v m` is `∀ m, p (.int m) m`. A postcondition "the result is
    an integer `m` such that ..." gives this goal shape at calls. `simp` can't
    substitute `v` there by itself, because `m` comes after `v`. -/
@[simp] theorem forall_eq_int {p : Value → Int → Prop} :
    (∀ v m, v = .int m → p v m) ↔ ∀ m, p (.int m) m := by
  constructor
  case mp =>
    intro h m
    exact h _ m rfl
  case mpr =>
    intro h v m hv
    rw [hv]
    exact h m
/-- The element `j` of `l.set i a`, without a condition on the length of `l`. After a write
    `x := v` to the global variable at the address `i`, `simp` reads the new store with it:
    a hypothesis `μ[i]? = some _` then gives `some a`. -/
@[simp] theorem getElem?_set_of {α : Type} {l : List α} {i j : Nat} {a : α} :
    (l.set i a)[j]? = if i = j then (fun _ => a) <$> l[j]? else l[j]? := by
  by_cases h : i = j
  case pos =>
    subst h
    simp only [ite_true]
    exact List.getElem?_set_self'
  case neg =>
    simp only [h, ite_false]
    exact List.getElem?_set_ne h

/-- `|a / b| ≤ |a|`, and `a / b` has the sign of `a` when `0 ≤ b`, for the truncating
    division, as facts that `omega` can use: `omega` treats `Int.tdiv a b` as an unknown when
    `b` isn't a constant. -/
theorem tdiv_bound (a b : Int) :
    (0 ≤ a → -a ≤ a.tdiv b ∧ a.tdiv b ≤ a) ∧ (a ≤ 0 → a ≤ a.tdiv b ∧ a.tdiv b ≤ -a) ∧
      (0 ≤ a → 0 ≤ b → 0 ≤ a.tdiv b) ∧ (a ≤ 0 → 0 ≤ b → a.tdiv b ≤ 0) := by
  -- `|a / b| = |a| / |b| ≤ |a|`
  have h := Int.natAbs_tdiv a b
  have hle : a.natAbs.div b.natAbs ≤ a.natAbs := Nat.div_le_self a.natAbs b.natAbs
  have habs : (a.tdiv b).natAbs ≤ a.natAbs := by omega
  -- the signs: `(-a) / b = -(a / b)`
  have hpos : 0 ≤ a → 0 ≤ b → 0 ≤ a.tdiv b := Int.tdiv_nonneg
  have hneg : a ≤ 0 → 0 ≤ b → a.tdiv b ≤ 0 := by
    intro ha hb
    have := Int.tdiv_nonneg (a := -a) (b := b) (by omega) hb
    rw [Int.neg_tdiv] at this
    omega
  omega

/-- For `omega`, which doesn't know `Int.tmod`. -/
theorem tmod_facts (a b : Int) :
    (0 ≤ a → a.tmod b = a % b) ∧ (a ≤ 0 → a.tmod b = -((-a) % b)) := by
  constructor
  case left => exact Int.tmod_eq_emod_of_nonneg
  case right =>
    intro h
    rw [← Int.tmod_eq_emod_of_nonneg (by omega : 0 ≤ -a), Int.neg_tmod, Int.neg_neg]

open Lean Meta Elab Tactic in
/-- The arguments `a` and `b` of each `op a b` in `e` that has no bound variable. -/
partial def opArgs (op : Name) (e : Lean.Expr) : List (Lean.Expr × Lean.Expr) :=
  let here :=
    if e.isAppOfArity op 2 && !e.hasLooseBVars then [(e.appFn!.appArg!, e.appArg!)]
    else []
  here ++ match e with
    | .app f a => opArgs op f ++ opArgs op a
    | .lam _ t b _ | .forallE _ t b _ => opArgs op t ++ opArgs op b
    | .letE _ t v b _ => opArgs op t ++ opArgs op v ++ opArgs op b
    | .mdata _ b => opArgs op b
    | _ => []

open Lean Meta Elab Tactic in
/-- `tdiv_bound a b` for each `Int.tdiv a b` in the goal and its hypotheses, and
    `tmod_facts a b` for each `Int.tmod a b`. -/
elab "div_facts" : tactic => withMainContext do
  let mut es := #[← instantiateMVars (← getMainTarget)]
  for d in ← getLCtx do
    if !d.isImplementationDetail then es := es.push (← instantiateMVars d.type)
  for (op, fact) in [(``Int.tdiv, ``Diva.tdiv_bound), (``Int.tmod, ``Diva.tmod_facts)] do
    for (a, b) in es.toList.flatMap (opArgs op) do
      let (_, g) ← (← getMainGoal).note `hdiv (mkAppN (mkConst fact) #[a, b])
      replaceMainGoal [g]

/-- `omega` with `div_facts`. If it fails, `simp` first, with the hypotheses as rewrite
    rules: a `requires` such as `0 <= i < 3` shows that an index in the store is in bounds.
    Then `simp_all`, which also rewrites the hypotheses with each other: `μ'[0]? = μ[0]?` and
    `μ[0]? = some [.int x]` give what `μ'` holds. Then `simp_all` with the reads and writes
    of references, such as `derefV`, and the equations `x = t` it gives are substituted. If all
    fail, `omega` again, for its error message. -/
macro "omega_store" : tactic =>
  `(tactic| first | (div_facts; omega) | (simp [*] <;> div_facts <;> omega) |
    (simp_all <;> div_facts <;> omega) |
    (simp_all [Outcome.isOk, refV, derefV, assignV, allocV, getV, setV, lenV,
      payloadV, fieldV, setFieldV, Value.elems] <;> (try subst_vars) <;>
      (try simp only [Value.isInt]) <;> div_facts <;> omega) | (div_facts; omega))

open Lean Meta Elab Tactic in
/-- Introduce a hypothesis `μ[l]? = c`, which says what the store `μ` holds at the address
    `l`, and simplify the goal with it. Fails on any other hypothesis. The contracts of
    functions with global variables give such hypotheses. -/
elab "intro_store" : tactic => withMainContext do
  let .forallE _ ty _ _ := ← whnfR (← getMainTarget) | throwError "no hypothesis to introduce"
  let ty ← instantiateMVars ty
  unless ty.isAppOfArity ``Eq 3 && ty.appFn!.appArg!.isAppOf ``GetElem?.getElem? do
    throwError "not a fact about the store"
  evalTactic (← `(tactic| (intro h; simp only [h]; try simp)))

open Lean Meta Elab Tactic in
/-- Split a hypothesis `p ∧ q` into `p` and `q`, still to introduce. The value or the store
    after an `if` gives such a hypothesis: one fact for each branch. -/
elab "intro_and" : tactic => withMainContext do
  let .forallE _ ty _ _ := ← whnfR (← getMainTarget) | throwError "no hypothesis to introduce"
  unless (← instantiateMVars ty).isAppOf ``And do
    throwError "not an ∧"
  evalTactic (← `(tactic| refine and_imp.mpr ?_))

open Lean Meta Elab Tactic in
/-- Split a hypothesis `∃ x, p ∧ q` into `x`, `p` and `q`. -/
elab "intro_exists" : tactic => withMainContext do
  let .forallE _ ty _ _ := ← whnfR (← getMainTarget) | throwError "no hypothesis to introduce"
  unless (← instantiateMVars ty).isAppOf ``Exists do
    throwError "not an ∃"
  evalTactic (← `(tactic| simp only [forall_exists_index, and_imp]))

open Lean Meta Elab Tactic in
/-- Remove each `∃ x` of the goal where an equation `x = t` or `t = x` gives `x`. The
    precondition of a call on a record gives such a goal. -/
elab "use_eqs" : tactic => withMainContext do
  unless (← instantiateMVars (← whnfR (← getMainTarget))).isAppOf ``Exists do
    throwError "not an ∃"
  evalTactic (← `(tactic| simp only [Value.record.injEq, List.cons.injEq, Value.int.injEq,
    and_assoc, and_true, true_and, exists_and_left, exists_and_right, exists_eq_left,
    exists_eq_left', exists_eq_right, exists_eq_right']))

open Lean Meta Elab Tactic in
/-- Introduce a hypothesis `a = b` between two values, substitute it, and simplify the
    goal: the lengths of lists written out, and `::` or records on both sides. Fails on any
    other hypothesis, but `a = b ∧ q`, which it splits. The proofs by `vc` of code on lists
    give such hypotheses. -/
elab "intro_value" : tactic => withMainContext do
  let .forallE _ ty _ _ := ← whnfR (← getMainTarget) | throwError "no hypothesis to introduce"
  let ty ← instantiateMVars ty
  let isValueEq (e : Lean.Expr) := e.isAppOfArity ``Eq 3 && e.appFn!.appFn!.appArg!.isConstOf ``Value
  -- `a = b ∧ q → p` becomes `a = b → q → p`
  if ty.isAppOfArity ``And 2 && isValueEq ty.appFn!.appArg! then
    evalTactic (← `(tactic| simp only [and_imp]))
    return
  unless isValueEq ty do
    throwError "not an equality of values"
  -- `.int a = .int b` becomes `a = b`, so that `subst` can use it
  evalTactic (← `(tactic|
    (intro h; (try simp only [Value.int.injEq, Value.record.injEq, List.cons.injEq] at h);
     (try subst h); try simp only
     [Value.isProperList, Value.isInt, Value.allInts, Bool.and_eq_true, Value.length,
     Value.lengthNat, Value.cons.injEq, Value.int.injEq, Value.record.injEq, List.cons.injEq,
     reduceCtorEq, not_false_eq_true, not_true_eq_false, true_implies, false_implies, and_imp,
     implies_true])))

open Lean Meta Elab Tactic in
/-- Introduce a hypothesis that an operation on the store gives a value, such as
    `derefV μ r = .ok v` or `getV μ a i = .ok v`. Compute the operation with `simp` and the
    hypotheses before, and substitute the value it gives. Fails on any other hypothesis. The
    proofs by `vc` of code with references and arrays give such hypotheses. -/
elab "intro_cell" : tactic => withMainContext do
  let .forallE _ ty _ _ := ← whnfR (← getMainTarget) | throwError "no hypothesis to introduce"
  let ty ← instantiateMVars ty
  unless ty.isAppOfArity ``Eq 3 && ty.appFn!.appFn!.appArg!.isConstOf ``Outcome do
    throwError "not an outcome"
  evalTactic (← `(tactic|
    (intro h; simp [refV, derefV, assignV, allocV, getV, setV, lenV, payloadV,
       fieldV, setFieldV, Value.elems, *] at h; (try subst h);
     try simp only [Value.isInt, Value.int.injEq, true_implies, forall_eq'])))

open Lean in
/-- What `useGuard` does next with a hypothesis. -/
inductive GuardStep where
  | apply (h : FVarId) (pf q : Lean.Expr)
  | drop (h : FVarId)
  | byCases (p : Lean.Expr)

open Lean Meta in
/-- For a comparison `p` of integers, the comparison `p'` that holds when `p` doesn't, and
    the proof of `p` from a proof of `¬ p'`: `b ≤ a` for `a < b`, and `b < a` for `a ≤ b`.
    `simp` writes `¬ a < b` as `b ≤ a`, so a guard and a fact can have either form. -/
def intOpposite (p : Lean.Expr) : MetaM (Option (Lean.Expr × (Lean.Expr → MetaM Lean.Expr))) := do
  if let some (ty, _, a, b) := p.app4? ``LT.lt then
    if ty.isConstOf ``Int then
      return some (← mkAppM ``LE.le #[b, a],
        fun h => do mkAppM ``Iff.mp #[← mkAppOptM ``Int.not_le #[some b, some a], h])
  if let some (ty, _, a, b) := p.app4? ``LE.le then
    if ty.isConstOf ``Int then
      return some (← mkAppM ``LT.lt #[b, a],
        fun h => do mkAppM ``Iff.mp #[← mkAppOptM ``Int.not_lt #[some b, some a], h])
  return none

open Lean Meta in
/-- One step on the hypotheses `h : p → q` of `g`. `h` becomes `q` if `p` is a hypothesis,
    back in the goal if `q` is a read of the store, a `∧` or an `∃`. `h` is removed if `¬ p`
    is. If neither is, the goal is split by cases on `p`. Also gives whether a fact went back in
    the goal. `none` if there is no such `h`. -/
def useGuard (g : MVarId) : MetaM (Option (List MVarId × Bool)) := do
  let next : Option GuardStep ← g.withContext do
    let mut facts : Std.HashMap Lean.Expr FVarId := {}
    for d in ← getLCtx do
      if !d.isImplementationDetail then
        facts := facts.insert (← instantiateMVars d.type) d.fvarId
    let mut undecided : Option Lean.Expr := none
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      let .forallE _ p q _ := ty | continue
      if q.hasLooseBVars || !(← isProp p) then continue
      if let some hp := facts[p]? then
        return some (.apply d.fvarId (mkApp d.toExpr (.fvar hp)) q)
      if facts.contains (mkNot p) || (p.not?.map facts.contains).getD false then
        return some (.drop d.fvarId)
      if let some (p', proof) ← intOpposite p then
        if facts.contains p' then
          return some (.drop d.fvarId)
        if let some hn := facts[mkNot p']? then
          return some (.apply d.fvarId (mkApp d.toExpr (← proof (.fvar hn))) q)
      if undecided.isNone then undecided := some (p.not?.getD p)
    return undecided.map .byCases
  match next with
  | none => return none
  | some (.apply h pf q) =>
    let name ← g.withContext do return (← h.getDecl).userName
    let (fv, g) ← g.note name pf (some q)
    let g ← g.tryClear h
    -- a read of the store, a `∧` or an `∃` goes back in the goal, for `intro_cell`,
    -- `intro_and` or `intro_exists`
    let isCell := q.isAppOfArity ``Eq 3 && q.appFn!.appFn!.appArg!.isConstOf ``Outcome
    if !isCell && !q.isAppOfArity ``And 2 && !q.isAppOf ``Exists then return some ([g], false)
    let (_, g) ← g.revert #[fv]
    return some ([g], true)
  | some (.drop h) => return some ([← g.tryClear h], false)
  | some (.byCases p) =>
    let (pos, neg) ← g.byCases p
    return some ([pos.mvarId, neg.mvarId], false)

open Lean Meta in
/-- `useGuard` as long as it can, on each goal that it gives. It stops on a goal where a fact
    went back in the goal. `none` if there is no guard to use. -/
partial def useGuards (g : MVarId) : MetaM (Option (List MVarId)) := do
  let some (gs, back) ← useGuard g | return none
  if back then return some gs
  let mut out := []
  for g in gs do
    out := out ++ (← useGuards g).getD [g]
  return some out

open Lean Elab Tactic in
/-- `useGuards` on the main goal. Fails if there is no guard to use. -/
elab "use_guards" : tactic => do
  let some gs ← useGuards (← getMainGoal) | throwError "no guard"
  replaceMainGoal gs

open Lean Meta in
/-- Substitute each hypothesis `a = b` between two values where `a` or `b` is a name, such
    as `l = h :: t`. `none` if there is none. -/
partial def substValues (g : MVarId) : MetaM (Option MVarId) := do
  let h? ← g.withContext do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      let some (t, a, b) := ty.eq? | continue
      unless t.isConstOf ``Value do continue
      if (a.isFVar && !b.containsFVar a.fvarId!) || (b.isFVar && !a.containsFVar b.fvarId!) then
        return some d.fvarId
    return none
  match h? with
  | none => return none
  | some h =>
    let g' ← subst g h
    return some ((← substValues g').getD g')

open Lean Elab Tactic in
/-- `substValues` on the main goal, then simplify the lists written out that it gives:
    their lengths, and `::` or records on both sides of an equality. Fails if there is
    nothing to substitute. -/
elab "subst_values" : tactic => do
  let some g ← substValues (← getMainGoal) | throwError "no equality of values"
  replaceMainGoal [g]
  evalTactic (← `(tactic| try simp only [Value.isProperList, Value.isInt, Value.allInts,
    Bool.and_eq_true, Value.length, Value.lengthNat, Value.cons.injEq, Value.int.injEq,
    Value.record.injEq, List.cons.injEq,
    reduceCtorEq, not_false_eq_true, not_true_eq_false, true_implies, false_implies, and_imp,
    implies_true] at *))

/-- Introduce the hypotheses and split each `∧` of the goal, as `split_omega` does. -/
macro "intro_all" : tactic =>
  `(tactic| repeat' (first
      | intro_store | intro_value | intro_cell | intro_exists | use_eqs | intro_and | (intro)
      | (apply And.intro)))

/-- Prove a goal of integer arithmetic made of `∧`, `→` and `∀`, such as a `Vc` formula: introduce, split each `∧` (in every goal: `repeat'`), use the guards
    (`use_guards`, and introduce what it frees), substitute the equalities of values (`subst_values`) and the equations
    `x = t` (`subst_vars`), and run `omega`.
    Each division and remainder gets facts from `div_facts`. A fact about the store
    simplifies the goal (`intro_store`). A hypothesis `∃ x, p` gives `x` and `p`
    (`intro_exists`). A goal `∃ x, x = t ∧ p` is `p` with `t` (`use_eqs`).
    A read of a reference is computed (`intro_cell`). A hypothesis `p ∧ q` is split
    (`intro_and`).
    If `omega_store` fails, the argument of a constructor and the fields of a record are
    computed, again as long as this changes the goal, and it runs again.
    If all fail, `omega` again, for its error message. -/
macro "split_omega" : tactic =>
  `(tactic| intro_all <;>
    (repeat' (use_guards <;> intro_all)) <;> (try subst_values) <;> (try subst_vars) <;>
    first | omega_store |
    ((repeat (simp only [Value.isCtor, payloadV, fieldV, setFieldV, Value.elems, Outcome.isOk,
      Outcome.ok.injEq, Value.int.injEq, List.getElem?_cons_succ, List.getElem?_cons_zero,
      List.length_cons, List.length_nil, List.set_cons_succ, List.set_cons_zero, Nat.reduceAdd,
      Nat.reduceLT, Nat.zero_add, ↓reduceIte] at * <;> (try subst_values))) <;> omega_store) |
    (div_facts; omega))

open Lean Meta Elab Tactic in
/-- `kernel_show P`: the goal becomes `P`, as with `show`, but only the kernel checks that `P`
    is the goal, when it checks the theorem. The kernel shares its work on the terms. `show`
    doesn't, and takes a time exponential in the number of `forall_`s of a `Formula`. -/
elab "kernel_show " t:term : tactic => withMainContext do
  let g ← getMainGoal
  let p ← instantiateMVars (← elabTerm t (mkSort .zero))
  let g' ← mkFreshExprSyntheticOpaqueMVar p (← g.getTag)
  g.assign g'
  replaceMainGoal [g'.mvarId!]

open Lean Elab Tactic in
/-- The proof of a goal that `vc` doesn't cover: it fails with a message, without the goal. -/
elab "vc_unsupported" : tactic =>
  throwError "`vc` doesn't support a construct of this code yet"

end Diva
