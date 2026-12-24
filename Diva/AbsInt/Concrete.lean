import Diva.AbsInt.Aeval

/-!
# What abstract values describe (proved)

`AVal.mem a v`: the abstract value `a` describes the value `v`. For a closure, the summary
of `a` must hold for its body, checked with `aeval`. `AEnv.Bound σ ρ`: every name of `σ`
is bound in `ρ`.
-/

namespace Diva.AbsInt

open AbsDomain NumDomain

/-- Every variable that `σ` knows is bound in `ρ`. -/
def AEnv.Bound (σ : AEnv A) (ρ : Env) : Prop :=
  ∀ x, (σ.lookup x).isSome = true → (ρ.lookup x).isSome = true

/-- The abstract environment that the body of a closure `fun x -> b` of the group `s` is
    checked in: `x` in the precondition `P`, and each function `m` of `s` bound to its
    summary `G m`. -/
def bodyEnv [NumDomain A] (s : Group) (G : Var × Var × Expr → Summary A) (x : Var)
    (P : Flat A) (σ : AEnv A) : AEnv A :=
  (x, AVal.ofFlat P) :: groupAEnv s G σ

/-- The body of `let rec f x = b` is checked with `f` bound to its summary. -/
theorem bodyEnv_self [NumDomain A] (f x : Var) (b : Expr) (S : Summary A) (σ : AEnv A) :
    bodyEnv [(f, x, b)] (fun _ => S) x S.pre σ =
      (x, AVal.ofFlat S.pre) :: (f, AVal.summary S) :: σ := by
  simp [bodyEnv, groupAEnv]

/-- The checks of a closure's body `b`, analyzed in `σ`, against the preconditions
    `Ps` of its other parameters, the result `R` and `F` (whether it may fail).

    `b` must start with one `fun` per precondition in `Ps`. Each parameter is
    analyzed in its precondition. The last body's result must be in `R`, and if
    `F` is `false`, the last body must not fail, by the checks with or without the facts
    (`AState.start`). -/
def Checked [NumDomain A] (H : Hints A) :
    AEnv A → Expr → List (Flat A) → Flat A → Bool → Prop
  | σ, b, [], R, F => ∃ r, (aevalM false false H (.start r) σ b).flat.sub R ∧
      (F = false → mayFailM false false H (.start r) σ b = false)
  | σ, .lam y b, P :: Ps, R, F => Checked H ((y, AVal.ofFlat P) :: σ) b Ps R F
  | _, _, _ :: _, _, _ => False

/-- Each function `m = (g, y, c)` of the group `s` was checked against its summary `G m`:
    its body `c`, in the abstract environment where `y` is in the precondition of `G m`
    and each function of `s` has its summary (`bodyEnv`). -/
def GroupChecked [NumDomain A] (H : Hints A) (s : Group) (G : Var × Var × Expr → Summary A)
    (σ : AEnv A) : Prop :=
  ∀ m ∈ s, Checked H (bodyEnv s G m.2.1 (G m).pre σ) m.2.2 (G m).rest (G m).res (G m).fails

/-- The empty group, of a closure `fun x -> b`, has nothing to check. -/
theorem GroupChecked.nil [NumDomain A] {H : Hints A} {G : Var × Var × Expr → Summary A}
    {σ : AEnv A} : GroupChecked H [] G σ := by
  intro m hm
  cases hm


/-- The group of `let rec f x = b` is `f` alone: checking the group is checking `b`. -/
theorem GroupChecked.single [NumDomain A] {H : Hints A} {f x : Var} {b : Expr}
    {S : Summary A} {σ : AEnv A}
    (hchk : Checked H (bodyEnv [(f, x, b)] (fun _ => S) x S.pre σ) b S.rest S.res S.fails) :
    GroupChecked H [(f, x, b)] (fun _ => S) σ := by
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  exact hchk

/-- `fun x -> b` (of the group `s`) keeps the promises of `S`: its body was checked in `σ`
    against a summary `S₀` that accepts more arguments, returns fewer values and fails less
    than `S`. `G` gives the summaries of the functions of `s`. -/
def Promises [NumDomain A] (H : Hints A) (σ : AEnv A) (G : Var × Var × Expr → Summary A)
    (s : Group) (x : Var) (b : Expr) (S : Summary A) : Prop :=
  ∃ S₀ : Summary A, S.pre.sub S₀.pre ∧ Flat.subs S.rest S₀.rest ∧ S₀.res.sub S.res ∧
    (S.fails = false → S₀.fails = false) ∧
    Checked H (bodyEnv s G x S₀.pre σ) b S₀.rest S₀.res S₀.fails

/-- Concretisation: the values `a` describes. A closure is described by the summary `S`
    of `a` if its body was checked against a summary that promises at least what `S`
    promises, in an abstract environment that describes the closure's environment. -/
inductive AVal.mem {A : Type} [NumDomain A] : AVal A → Value → Prop where
  -- a value described by the flags and the integers of `a`
  | flat {a : AVal A} {v : Value} : a.toFlat.mem v → AVal.mem a v
  -- a closure described by the summary `a.sum`. `G` gives the summary of each function
  -- of the closure's group `s`.
  | sum {a : AVal A} {S S₀ : Summary A} {s : Group} {x : Var} {b : Expr}
      {ρ : Env} {σm : Summary A → AEnv A} (H : Hints A) (σ : AEnv A)
      (G : Var × Var × Expr → Summary A) :
      a.sum = some S →
      -- `S₀` promises at least as much as `S`: it accepts at least the same
      -- arguments, returns at most the same values, and fails only if `S` may
      S.pre.sub S₀.pre → Flat.subs S.rest S₀.rest → S₀.res.sub S.res →
      (S.fails = false → S₀.fails = false) →
      -- `σ` describes `ρ`
      (∀ y w, ρ.lookup y = some w → AVal.mem (σ.get y) w) → σ.Bound ρ →
      -- the body was checked against `S₀`, and each function of the group against its
      -- summary
      Checked H (bodyEnv s G x S₀.pre σ) b S₀.rest S₀.res S₀.fails → GroupChecked H s G σ →
      -- the closure also keeps the promises of the other summaries `T` of `a`. Each one was
      -- checked in its own abstract environment `σm T`, which describes `ρ`.
      (∀ T ∈ a.more, Promises H (σm T) G s x b T) →
      (∀ T ∈ a.more, ∀ y w, ρ.lookup y = some w → AVal.mem ((σm T).get y) w) →
      (∀ T ∈ a.more, (σm T).Bound ρ) → (∀ T ∈ a.more, GroupChecked H s G (σm T)) →
      AVal.mem a (.clos s x b ρ)
  -- a list whose elements are in `a.elems`, and that is `[]` only if `a.mayNil`
  | list {a : AVal A} {e : Flat A} {v : Value} :
      a.elems = some e → e.listMem v → (v = .nil → a.mayNil = true) → AVal.mem a v

namespace AVal

variable {A : Type} [NumDomain A]

/-- A closure in `a`, not through its flags (`hflat`), keeps the promises of each summary
    of `a`. -/
theorem mem_promises {a : AVal A} {s : Group} {x : Var} {b : Expr} {ρ : Env}
    (h : a.mem (.clos s x b ρ)) (hflat : a.toFlat.mem (.clos s x b ρ) → False) :
    ∃ (H : Hints A) (G : Var × Var × Expr → Summary A), ∀ T ∈ a.sums, ∃ σ : AEnv A,
      Promises H σ G s x b T ∧ (∀ y w, ρ.lookup y = some w → (σ.get y).mem w) ∧
      σ.Bound ρ ∧ GroupChecked H s G σ := by
  cases h with
  | flat hf => exact (hflat hf).elim
  | list _ hm _ => exact hm.elim   -- a closure is not a list
  | @sum _ S S₀ _ _ _ _ σm H σ G hS hP hPs hR hF hd hB hchk hgrp hmore hmd hmB hmg =>
    refine ⟨H, G, fun T hT => ?_⟩
    simp only [sums, hS] at hT
    cases hT with
    | head =>
      -- the first summary
      exact ⟨σ, ⟨S₀, hP, hPs, hR, hF, hchk⟩, hd, hB, hgrp⟩
    | tail _ hT => exact ⟨σm T, hmore T hT, hmd T hT, hmB T hT, hmg T hT⟩

/-- The closure of a summary `S` alone (`AVal.summary`), checked as `AVal.mem.sum` says. -/
theorem mem_summary {S S₀ : Summary A} {s : Group} {x : Var} {b : Expr} {ρ : Env}
    (H : Hints A) (σ : AEnv A) (G : Var × Var × Expr → Summary A)
    (hP : S.pre.sub S₀.pre) (hPs : Flat.subs S.rest S₀.rest) (hR : S₀.res.sub S.res)
    (hF : S.fails = false → S₀.fails = false)
    (hd : ∀ y w, ρ.lookup y = some w → (σ.get y).mem w) (hB : σ.Bound ρ)
    (hchk : Checked H (bodyEnv s G x S₀.pre σ) b S₀.rest S₀.res S₀.fails)
    (hgrp : GroupChecked H s G σ) : (summary S).mem (.clos s x b ρ) :=
  .sum (σm := fun _ => σ) H σ G rfl hP hPs hR hF hd hB hchk hgrp (by simp [summary])
    (by simp [summary]) (by simp [summary]) (by simp [summary])

theorem mem_ofFlat {f : Flat A} {v : Value} (h : f.mem v) : (ofFlat f).mem v := .flat h

theorem mem_top (v : Value) : (top : AVal A).mem v := .flat (Flat.mem_top v)

theorem mem_bool (b : Bool) : (bools b !b : AVal A).mem (.bool b) := by
  cases b <;> exact .flat rfl

theorem mem_bools {p : Bool × Bool} {P : Prop} [Decidable P]
    (h : (P → p.1 = true) ∧ (¬ P → p.2 = true)) :
    (bools p.1 p.2 : AVal A).mem (.bool (decide P)) := .flat (Flat.mem_bools h)

theorem mem_int {a : AVal A} {n : Int} (h : a.mem (.int n)) : γ a.int n := by
  cases h with
  | flat h => exact h
  | list _ hm _ => exact hm.elim   -- not a list

theorem mem_tt {a : AVal A} (h : a.mem (.bool true)) : a.tt = true := by
  cases h with
  | flat h => exact h
  | list _ hm _ => exact hm.elim   -- not a list

theorem mem_ff {a : AVal A} (h : a.mem (.bool false)) : a.ff = true := by
  cases h with
  | flat h => exact h
  | list _ hm _ => exact hm.elim   -- not a list

theorem mem_unit {a : AVal A} (h : a.mem .unit) : a.unit = true := by
  cases h with
  | flat h => exact h
  | list _ hm _ => exact hm.elim   -- not a list

theorem mem_flat {a : AVal A} {v : Value} (h : a.mem v) : a.flat.mem v := by
  cases h with
  | flat h =>
    -- the same values, and possibly more closures
    cases v
    case bool c => cases c <;> simp_all [Flat.mem, flat]
    all_goals simp_all [Flat.mem, flat]
  | sum _ _ _ hS =>
    -- a closure of the summary: now "any closure"
    simp [Flat.mem, flat, hS]
  | list hE hm _ =>
    -- a list of `a.elems`: now "any list"
    cases v
    case nil | cons => simp [Flat.mem, flat, hE]
    all_goals exact hm.elim

/-- A list described by `a.elems` is described by an `AVal` whose `elems` and
    `mayNil` are those of `join a b`. -/
theorem mem_elems_l {a b : AVal A} {t : Flat A} {s : Option (Summary A)} {e : Flat A}
    {v : Value} (he : a.elems = some e) (hm : e.listMem v) (hn : v = .nil → a.mayNil = true) :
    ({ toFlat := t, sum := s, elems := Option.merge Flat.join a.elems b.elems,
       mayNil := (a.elems.isSome && a.mayNil) || (b.elems.isSome && b.mayNil) } : AVal A).mem v := by
  rw [he]
  -- `[]` only if `a.mayNil`
  cases b.elems with
  | none => exact .list rfl hm (fun hv => by simp [hn hv])
  | some e' =>
    exact .list rfl (Flat.listMem_mono (fun w hw => Flat.mem_join_l hw) v hm)
      (fun hv => by simp [hn hv])

/-- A list described by `b.elems` is described by an `AVal` whose `elems` and
    `mayNil` are those of `join a b`. -/
theorem mem_elems_r {a b : AVal A} {t : Flat A} {s : Option (Summary A)} {e : Flat A}
    {v : Value} (he : b.elems = some e) (hm : e.listMem v) (hn : v = .nil → b.mayNil = true) :
    ({ toFlat := t, sum := s, elems := Option.merge Flat.join a.elems b.elems,
       mayNil := (a.elems.isSome && a.mayNil) || (b.elems.isSome && b.mayNil) } : AVal A).mem v := by
  rw [he]
  -- `[]` only if `b.mayNil`
  cases a.elems with
  | none => exact .list rfl hm (fun hv => by simp [hn hv])
  | some e' =>
    exact .list rfl (Flat.listMem_mono (fun w hw => Flat.mem_join_r hw) v hm)
      (fun hv => by simp [hn hv])

theorem mem_join_l {a b : AVal A} {v : Value} (h : a.mem v) : (a.join b).mem v := by
  dsimp only [join, join.joinSum]
  split
  next S T hS hT =>
    split
    next hpre =>
      cases h with
      | flat h => exact .flat (Flat.mem_items (Flat.mem_join_l h))
      | list hE hm hn => exact mem_elems_l hE hm hn
      | sum H σ G hS' hP hPs hR hF hd hB hchk hgrp =>
        -- The closure is described by `a`'s summary `S`. We show that it is also
        -- described by the joined summary
        -- `⟨S.pre, S.rest, S.res ⊔ T.res, S.fails || T.fails⟩`.
        rw [hS] at hS'
        cases hS'
        -- Same preconditions. A result in `S.res` is also in `S.res ⊔ T.res`.
        refine .sum (σm := fun _ => σ) H σ G rfl hP hPs (fun w hw => Flat.mem_join_l (hR w hw)) ?_ hd hB hchk
          hgrp (by simp) (by simp) (by simp) (by simp)
        -- If `S.fails || T.fails` is `false`, then `S.fails` is `false`.
        intro h
        simp only [Bool.or_eq_false_iff] at h
        exact hF h.1
    next => exact .flat (Flat.mem_items (Flat.mem_join_l (mem_flat h)))
  next S hS hT =>
    cases h with
    | flat h => exact .flat (Flat.mem_items (Flat.mem_join_l h))
    | list hE hm hn => exact mem_elems_l hE hm hn
    | sum H σ G hS' hP hPs hR hF hd hB hchk hgrp =>
      -- the summary is kept
      rw [hS] at hS'
      exact .sum (σm := fun _ => σ) H σ G hS' hP hPs hR hF hd hB hchk hgrp (by simp) (by simp) (by simp) (by simp)
  next _ _ hS =>
    cases h with
    | flat h => exact .flat (Flat.mem_items (Flat.mem_join_l h))
    | list hE hm hn => exact mem_elems_l hE hm hn
    | sum _ _ _ hS' =>
      -- `a` has no summary
      rw [hS] at hS'
      cases hS'

theorem mem_join_r {a b : AVal A} {v : Value} (h : b.mem v) : (a.join b).mem v := by
  dsimp only [join, join.joinSum]
  split
  next S T hS hT =>
    split
    next hpre =>
      simp only [Bool.and_eq_true] at hpre
      cases h with
      | flat h => exact .flat (Flat.mem_items (Flat.mem_join_r h))
      | list hE hm hn => exact mem_elems_r hE hm hn
      | sum H σ G hT' hP hPs hR hF hd hB hchk hgrp =>
        -- The closure is described by `b`'s summary `T`. We show that it is also
        -- described by the joined summary
        -- `⟨S.pre, S.rest, S.res ⊔ T.res, S.fails || T.fails⟩`.
        rw [hT] at hT'
        cases hT'
        -- `S`'s preconditions are equal to `T`'s (checked by `join`). A result in
        -- `T.res` is also in `S.res ⊔ T.res`.
        have hP' : S.pre.sub _ := fun w hw => hP w (Flat.mem_leq hw hpre.1.1.1)
        have hPs' := Flat.subs_of_leqs _ _ _ hpre.1.2 hPs
        refine .sum (σm := fun _ => σ) H σ G rfl hP' hPs' (fun w hw => Flat.mem_join_r (hR w hw)) ?_ hd hB hchk
          hgrp (by simp) (by simp) (by simp) (by simp)
        -- If `S.fails || T.fails` is `false`, then `T.fails` is `false`.
        intro h
        simp only [Bool.or_eq_false_iff] at h
        exact hF h.2
    next => exact .flat (Flat.mem_items (Flat.mem_join_r (mem_flat h)))
  next S hS hT =>
    cases h with
    | flat h => exact .flat (Flat.mem_items (Flat.mem_join_r h))
    | list hE hm hn => exact mem_elems_r hE hm hn
    | sum _ _ _ hT' =>
      -- `b` has no summary
      rw [hT] at hT'
      cases hT'
  next =>
    cases h with
    | flat h => exact .flat (Flat.mem_items (Flat.mem_join_r h))
    | list hE hm hn => exact mem_elems_r hE hm hn
    | sum H σ G hT' hP hPs hR hF hd hB hchk hgrp =>
      -- the summary is kept
      exact .sum (σm := fun _ => σ) H σ G hT' hP hPs hR hF hd hB hchk hgrp (by simp) (by simp) (by simp) (by simp)

/-! ### Lists -/

/-- `cons` describes `vh :: vt`. -/
theorem mem_cons {h t : AVal A} {vh vt : Value} (hh : h.mem vh) (ht : t.mem vt)
    (hl : vt.isList = true) : (h.cons t).mem (.cons vh vt) := by
  unfold cons
  split
  case isTrue =>
    exact .flat rfl
  case isFalse hnl =>
    cases ht
    case flat ht =>
      -- `vt` is a list, so `t` may be any list: excluded by the `if`
      cases vt
      case nil | cons => exact absurd ht hnl
      all_goals simp [Value.isList] at hl
    case sum =>
      -- `vt` is a closure, not a list
      simp [Value.isList] at hl
    case list hE hm hn =>
      -- the elements of `t`, joined with `h`
      rw [hE]
      refine AVal.mem.list rfl ?_ ?_
      · -- `listMem` of `vh :: vt`: `vh` and the elements of `vt` are in the join
        unfold Flat.listMem
        constructor
        · -- `vh` is in `h`, so in the join
          exact Flat.mem_join_r (mem_flat hh)
        · -- the elements of `vt` are in `e`, so in the join
          exact Flat.listMem_mono (fun w hw => Flat.mem_join_l hw) vt hm
      · -- `vh :: vt` is not `[]`
        intro hv
        cases hv

/-- `heads` describes the first element of a list. -/
theorem mem_heads {a : AVal A} {vh vt : Value} (h : a.mem (.cons vh vt)) :
    a.heads.mem vh := by
  unfold heads
  split
  case isTrue => exact Flat.mem_top vh
  case isFalse hnl =>
    cases h
    case flat h => exact absurd h hnl   -- `a` may be any list: excluded by the `if`
    case list hE hm hn =>
      -- the elements of `a`
      rw [hE]
      exact hm.1

/-- `tails` describes the tail of a list. -/
theorem mem_tails {a : AVal A} {vh vt : Value} (h : a.mem (.cons vh vt)) :
    a.tails.mem vt := by
  unfold tails
  split
  case isTrue => exact mem_top vt
  case isFalse hnl =>
    cases h
    case flat h => exact absurd h hnl   -- `a` may be any list: excluded by the `if`
    case list hE hm hn =>
      -- a list of the elements of `a`
      rw [hE]
      exact .list rfl hm.2 (fun _ => rfl)

/-- If `a` describes `[]`, `a` may be `[]`. -/
theorem mayBeNil_of_mem {a : AVal A} (h : a.mem .nil) : a.mayBeNil = true := by
  cases h
  case flat h =>
    -- `a` may be any list
    have hl : a.list = true := h
    simp [mayBeNil, hl]
  case list hE _ hn => simp [mayBeNil, hE, hn rfl]

/-- If `a` describes a list `vh :: vt`, the first elements of `a` are not `⊥`. -/
theorem heads_not_bot {a : AVal A} {vh vt : Value} (h : a.mem (.cons vh vt)) :
    a.heads.leq Flat.bot = false := by
  cases hb : a.heads.leq Flat.bot
  case false => rfl
  case true => exact absurd (Flat.mem_leq (mem_heads h) hb) Flat.not_mem_bot

end AVal

end Diva.AbsInt
