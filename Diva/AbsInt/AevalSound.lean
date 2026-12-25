import Diva.AbsInt.Concrete
import Diva.AbsInt.DiffSound

/-!
# Soundness of the abstract evaluation (proved)

`aeval_sound`: if `σ` describes `ρ` and `e` runs to the value `v`, then `aeval H σ e`
describes `v`. The analysis along the code uses the facts of a state, which hold in the
environment of the run (`AState.RelsHold`).
-/

namespace Diva.AbsInt

open AbsDomain NumDomain

/-- `σ` describes the values of `ρ`. -/
def AEnv.Describes [NumDomain A] (σ : AEnv A) (ρ : Env) : Prop :=
  ∀ x v, ρ.lookup x = some v → (σ.get x).mem v

theorem within_mem [NumDomain A] {a : AVal A} {k : Flat A} {v : Value}
    (hw : a.within k = true) (h : a.mem v) : k.mem v :=
  Flat.mem_leq (AVal.mem_flat h) hw

theorem int_of_within [NumDomain A] {a : AVal A} {v : Value} (hw : a.within Flat.ints = true)
    (h : a.mem v) : ∃ n, v = .int n := by
  have hm := within_mem hw h
  cases v
  case int n => exact ⟨n, rfl⟩
  case bool b => cases b <;> simp [Flat.mem, Flat.ints, Flat.ofInt, Flat.bot] at hm
  all_goals simp [Flat.mem, Flat.ints, Flat.ofInt, Flat.bot] at hm

namespace AEnv

variable [NumDomain A] {σ : AEnv A} {ρ : Env}

/-- If `σ` describes `ρ`, adding `x ↦ a` to `σ` and `x ↦ v` to `ρ` keeps it so,
    provided `a` describes `v`. -/
theorem Describes.cons {x : Var} {a : AVal A} {v : Value} (hσ : σ.Describes ρ)
    (hv : a.mem v) : AEnv.Describes ((x, a) :: σ) ((x, v) :: ρ) := by
  unfold AEnv.Describes
  intro y w hy
  by_cases hxy : x = y
  · subst hxy
    simp [List.lookup] at hy
    subst hy
    simpa [get, List.lookup] using hv
  · have hyx : (y == x) = false := by simp; exact Ne.symm hxy
    simp [List.lookup, hyx] at hy
    simpa [get, List.lookup, hyx] using hσ y w hy

omit [NumDomain A] in
theorem Bound.cons {x : Var} {a : AVal A} {v : Value} (hb : σ.Bound ρ) :
    AEnv.Bound ((x, a) :: σ) ((x, v) :: ρ) := by
  intro y hy
  by_cases hxy : y = x
  · subst hxy
    simp [List.lookup]
  · have hne : (y == x) = false := by simpa using hxy
    simp only [List.lookup, hne] at hy ⊢
    exact hb y hy

omit [NumDomain A] in
/-- A variable that isn't bound is unknown to `σ`. -/
theorem Bound.none {x : Var} (hb : σ.Bound ρ) (hx : ρ.lookup x = none) :
    (σ.lookup x).isNone = true := by
  cases hs : σ.lookup x
  · rfl
  · have h := hb x (by simp [hs])
    simp [hx] at h

omit [NumDomain A] in
/-- The functions `ms` of a group `s`, bound to the abstract values `val m` and to their
    closures, keep `σ` bound in `ρ`. -/
theorem Bound.group {s : Group} {val : Var × Var × Expr → AVal A} (hb : σ.Bound ρ) :
    ∀ ms : Group,
      AEnv.Bound (ms.map (fun m => (m.1, val m)) ++ σ)
        (ms.map (fun (g, y, c) => (g, .clos s y c ρ)) ++ ρ)
  | [] => hb
  | (_, _, _) :: ms => (Bound.group hb ms).cons

/-- A closure's body is checked in an abstract environment that knows only
    variables bound in its call environment. -/
theorem Bound.body {s : Group} {G : Var × Var × Expr → Summary A} {x : Var}
    {P : Flat A} {va : Value} (hb : σ.Bound ρ) :
    (bodyEnv s G x P σ).Bound (callEnv s x ρ va) :=
  (Bound.group hb s).cons

/-- The functions `ms` of a group `s`, bound to the abstract values `val m` and to their
    closures, keep `σ` describing `ρ`, if `val m` describes the closure of each `m`. -/
theorem Describes.group {s : Group} {val : Var × Var × Expr → AVal A} (hσ : σ.Describes ρ) :
    ∀ ms : Group, (∀ m ∈ ms, (val m).mem (.clos s m.2.1 m.2.2 ρ)) →
      AEnv.Describes (ms.map (fun m => (m.1, val m)) ++ σ)
        (ms.map (fun (g, y, c) => (g, .clos s y c ρ)) ++ ρ)
  | [], _ => hσ
  | (g, y, c) :: ms, hm =>
    have hrest : ∀ m ∈ ms, (val m).mem (.clos s m.2.1 m.2.2 ρ) :=
      fun m hm' => hm m (List.mem_cons_of_mem _ hm')
    (Describes.group hσ ms hrest).cons (hm (g, y, c) (by simp))

/-- A closure's body is checked in an abstract environment that describes its call
    environment, if the argument meets the precondition `P`. -/
theorem Describes.body {H : Hints A} {s : Group} {G : Var × Var × Expr → Summary A}
    {x : Var} {P : Flat A} {va : Value} (hσ : σ.Describes ρ) (hB : σ.Bound ρ)
    (hgrp : GroupChecked H s G σ) (hv : P.mem va) :
    (bodyEnv s G x P σ).Describes (callEnv s x ρ va) := by
  -- each function of the group is described by its summary, by the checks of the group
  have hm : ∀ m ∈ s, (AVal.summary (G m)).mem (.clos s m.2.1 m.2.2 ρ) := fun m hm =>
    AVal.mem_summary H σ G (Flat.sub_refl _) (Flat.subs_refl _) (Flat.sub_refl _) id hσ hB
      (hgrp m hm) hgrp
  exact (Describes.group hσ s hm).cons (.flat hv)

omit [NumDomain A] in
theorem bind_bound {e : Expr} {a : AVal A} (hb : σ.Bound ρ) : (σ.bind e a).Bound ρ := by
  cases e
  case var x =>
    by_cases hk : (σ.lookup x).isSome
    · -- `x` was already known
      simp only [bind, hk, ↓reduceIte]
      intro y hy
      by_cases hxy : y = x
      · subst hxy
        exact hb y hk
      · have hne : (y == x) = false := by simpa using hxy
        simp only [List.lookup, hne] at hy
        exact hb y hy
    · simp only [bind, hk]
      exact hb
  all_goals exact hb

theorem narrowLt_bound {σ' : AEnv A} {l r : Expr} (hb : σ.Bound ρ)
    (h : σ.narrowLt l r = some σ') : σ'.Bound ρ := by
  unfold narrowLt at h
  split at h
  · cases h
    exact bind_bound (bind_bound hb)
  · cases h

theorem refineLt_bound {σ' : AEnv A} {l r : Expr} (hb : σ.Bound ρ)
    (h : σ.refineLt l r = some σ') : σ'.Bound ρ :=
  narrowLt_bound hb h

theorem narrowLe_bound {σ' : AEnv A} {l r : Expr} (hb : σ.Bound ρ)
    (h : σ.narrowLe l r = some σ') : σ'.Bound ρ := by
  unfold narrowLe at h
  split at h
  · cases h
    exact bind_bound (bind_bound hb)
  · cases h

theorem refineLe_bound {σ' : AEnv A} {l r : Expr} (hb : σ.Bound ρ)
    (h : σ.refineLe l r = some σ') : σ'.Bound ρ :=
  narrowLe_bound hb h

theorem refineEq_bound {σ' : AEnv A} {l r : Expr} (hb : σ.Bound ρ)
    (h : σ.refineEq l r = some σ') : σ'.Bound ρ := by
  unfold refineEq at h
  cases h
  exact bind_bound (bind_bound hb)

theorem narrowNe_bound {σ' : AEnv A} {l r : Expr} (hb : σ.Bound ρ)
    (h : σ.narrowNe l r = some σ') : σ'.Bound ρ := by
  unfold narrowNe at h
  split at h
  next =>
    split at h
    next =>
      cases h
      exact bind_bound (bind_bound hb)
    next => cases h
  next =>
    cases h
    exact hb

theorem lookup_join (σ₁ σ₂ : AEnv A) (x : Var) :
    (σ₁.join σ₂).lookup x = (σ₁.lookup x).map (·.join (σ₂.get x)) := by
  induction σ₁ with
  | nil => rfl
  | cons p σ₁ ih =>
    obtain ⟨y, a⟩ := p
    by_cases hxy : x = y
    · subst hxy
      simp [join, List.lookup]
    · have hb : (x == y) = false := beq_false_of_ne hxy
      simp only [join, List.map_cons, List.lookup, hb] at ih ⊢
      exact ih

theorem join_bound {σ₁ σ₂ : AEnv A} (hb : σ₁.Bound ρ) : (σ₁.join σ₂).Bound ρ := by
  intro x hx
  rw [lookup_join, Option.isSome_map] at hx
  exact hb x hx

theorem joinOpt_bound {o₁ o₂ : Option (AEnv A)} {σ' : AEnv A}
    (h₁ : ∀ σ₁, o₁ = some σ₁ → σ₁.Bound ρ) (h₂ : ∀ σ₂, o₂ = some σ₂ → σ₂.Bound ρ)
    (h : joinOpt o₁ o₂ = some σ') : σ'.Bound ρ := by
  cases o₁ with
  | some σ₁ =>
    cases o₂ with
    | some σ₂ =>
      simp only [joinOpt, Option.some.injEq] at h
      subst h
      exact join_bound (h₁ _ rfl)
    | none =>
      simp only [joinOpt, Option.some.injEq] at h
      subst h
      exact h₁ _ rfl
  | none => exact h₂ _ h

/-- Narrowing doesn't add variables. -/
theorem assume_bound {σ' : AEnv A} {c : Expr} {b : Bool} (hb : σ.Bound ρ)
    (h : σ.assume c b = some σ') : σ'.Bound ρ := by
  induction c generalizing σ σ' b
  case binop op l r _ _ =>
    cases op <;> cases b <;> simp only [assume] at h
    case lt.true  => exact refineLt_bound hb h
    case lt.false => exact refineLe_bound hb h
    case le.true  => exact refineLe_bound hb h
    case le.false => exact refineLt_bound hb h
    case gt.true  => exact refineLt_bound hb h
    case gt.false => exact refineLe_bound hb h
    case ge.true  => exact refineLe_bound hb h
    case ge.false => exact refineLt_bound hb h
    case eq.true  => exact refineEq_bound hb h
    case ne.false => exact refineEq_bound hb h
    case eq.false => exact narrowNe_bound hb h
    case ne.true  => exact narrowNe_bound hb h
    -- the other conditions don't narrow
    all_goals
      cases h
      exact hb
  -- `if a then t else e`: narrowed by `a`, then by `t` or `e`, on each way
  case ite a t e iha iht ihe =>
    simp only [assume] at h
    refine joinOpt_bound (fun σ₁ h₁ => ?_) (fun σ₁ h₁ => ?_) h
    · obtain ⟨σ₀, h₀, h₁⟩ := Option.bind_eq_some_iff.mp h₁
      exact iht (iha hb h₀) h₁
    · obtain ⟨σ₀, h₀, h₁⟩ := Option.bind_eq_some_iff.mp h₁
      exact ihe (iha hb h₀) h₁
  -- a literal: `σ` itself, or `none`
  case bool c =>
    simp only [assume] at h
    split at h
    · cases h
      exact hb
    · cases h
  all_goals
    simp only [assume] at h
    cases h
    exact hb

theorem join_describes_l {σ₁ σ₂ : AEnv A} (h : σ₁.Describes ρ) : (σ₁.join σ₂).Describes ρ := by
  intro x v hv
  have hx := h x v hv
  unfold AEnv.get at hx ⊢
  rw [lookup_join]
  cases hl : σ₁.lookup x
  · exact AVal.mem_top _
  · simp only [hl, Option.getD_some] at hx
    exact AVal.mem_join_l hx

theorem join_describes_r {σ₁ σ₂ : AEnv A} (h : σ₂.Describes ρ) : (σ₁.join σ₂).Describes ρ := by
  intro x v hv
  have hx := h x v hv
  show (((σ₁.join σ₂).lookup x).getD AVal.top).mem v
  rw [lookup_join]
  cases σ₁.lookup x
  · exact AVal.mem_top _
  · exact AVal.mem_join_r hx

/-- The first way was taken, with an environment that describes `ρ`. -/
theorem joinOpt_describes_l {o₁ o₂ : Option (AEnv A)} {σ₁ : AEnv A} (h : σ₁.Describes ρ)
    (h₁ : o₁ = some σ₁) : ∃ σ', joinOpt o₁ o₂ = some σ' ∧ σ'.Describes ρ := by
  subst h₁
  cases o₂
  · exact ⟨σ₁, rfl, h⟩
  · exact ⟨_, rfl, join_describes_l h⟩

/-- The second way was taken, with an environment that describes `ρ`. -/
theorem joinOpt_describes_r {o₁ o₂ : Option (AEnv A)} {σ₂ : AEnv A} (h : σ₂.Describes ρ)
    (h₂ : o₂ = some σ₂) : ∃ σ', joinOpt o₁ o₂ = some σ' ∧ σ'.Describes ρ := by
  subst h₂
  cases o₁
  · exact ⟨σ₂, rfl, h⟩
  · exact ⟨_, rfl, join_describes_r h⟩

theorem atom_sound {e : Expr} {μ μ' : Store} {v : Value} (hσ : σ.Describes ρ)
    (h : Eval ρ μ e (.ok v) μ') : (σ.atom e).mem v := by
  cases e
  case var x => cases h with | var hx => exact hσ x v hx
  case int => cases h; exact .flat (const_sound _)
  all_goals exact AVal.mem_top _

/-- Recording `a` for `e` keeps the description, if `a` describes `e`'s value. -/
theorem bind_sound {e : Expr} {a : AVal A} {μ μ' : Store} {v : Value} (hσ : σ.Describes ρ)
    (h : Eval ρ μ e (.ok v) μ') (ha : a.mem v) : (σ.bind e a).Describes ρ := by
  cases e
  case var x =>
    cases h with
    | var hx =>
      by_cases hk : (σ.lookup x).isSome
      · -- `x` is recorded with `a`
        simp only [bind, hk, ↓reduceIte]
        intro y w hy
        by_cases hxy : x = y
        · subst hxy
          rw [hx] at hy; cases hy
          simpa [get, List.lookup] using ha
        · have hyx : (y == x) = false := by simp; exact Ne.symm hxy
          simpa [get, List.lookup, hyx] using hσ y w hy
      · -- `σ` doesn't know `x`: nothing changes
        simp only [bind, hk]
        exact hσ
  all_goals exact hσ

/-- If `x = y` holds, `x` and `y` are the same value, and `eqMeet` describes it. -/
theorem eqMeet_sound {a b : AVal A} {va vb : Value} (ha : a.mem va) (hb : b.mem vb)
    (h : BinOp.eq.denote va vb = .ok (.bool true)) : va = vb ∧ (eqMeet a b).mem va := by
  cases va <;> cases vb <;> simp only [BinOp.denote] at h
  case int.int x y =>
    have hxy : x = y := by simpa using h
    subst hxy
    exact ⟨rfl, .flat (meet_sound (AVal.mem_int ha) (AVal.mem_int hb))⟩
  case bool.bool x y =>
    have hxy : x = y := by simpa using h
    subst hxy
    cases x
    · exact ⟨rfl, .flat (by simp [eqMeet, AVal.ofFlat, Flat.mem, AVal.mem_ff ha, AVal.mem_ff hb])⟩
    · exact ⟨rfl, .flat (by simp [eqMeet, AVal.ofFlat, Flat.mem, AVal.mem_tt ha, AVal.mem_tt hb])⟩
  case unit.unit =>
    exact ⟨rfl, .flat (by simp [eqMeet, AVal.ofFlat, Flat.mem, AVal.mem_unit ha, AVal.mem_unit hb])⟩
  all_goals cases h

theorem refineEq_sound {l r : Expr} {μ₁ μ₂ μ₃ μ₄ : Store} {va vb : Value}
    (hσ : σ.Describes ρ) (hl : Eval ρ μ₁ l (.ok va) μ₂) (hr : Eval ρ μ₃ r (.ok vb) μ₄)
    (h : BinOp.eq.denote va vb = .ok (.bool true)) :
    ∃ σ', σ.refineEq l r = some σ' ∧ σ'.Describes ρ := by
  -- both sides are the same value, which `eqMeet` describes
  obtain ⟨rfl, hm⟩ := eqMeet_sound (atom_sound hσ hl) (atom_sound hσ hr) h
  exact ⟨_, rfl, bind_sound (bind_sound hσ hr hm) hl hm⟩

theorem narrowLt_sound {l r : Expr} {μ₁ μ₂ μ₃ μ₄ : Store} {n m : Int}
    (hσ : σ.Describes ρ) (hl : Eval ρ μ₁ l (.ok (.int n)) μ₂)
    (hr : Eval ρ μ₃ r (.ok (.int m)) μ₄) (h : n < m) :
    ∃ σ', σ.narrowLt l r = some σ' ∧ σ'.Describes ρ := by
  have ha : γ (σ.atom l).int n := AVal.mem_int (atom_sound hσ hl)
  have hb : γ (σ.atom r).int m := AVal.mem_int (atom_sound hσ hr)
  -- `l < r` is possible, so `narrowLt` narrows instead of giving `none`
  have hmay := (cmpLt_sound ha hb).1 h
  unfold narrowLt
  rw [ite_eq_left hmay]
  -- the narrowed values still describe `l` and `r`
  have hp := assumeLt_sound ha hb h
  exact ⟨_, rfl, bind_sound (bind_sound hσ hr (.flat hp.2)) hl (.flat hp.1)⟩

theorem narrowNe_sound {l r : Expr} {μ₁ μ₂ μ₃ μ₄ : Store} {va vb : Value}
    (hσ : σ.Describes ρ) (hl : Eval ρ μ₁ l (.ok va) μ₂) (hr : Eval ρ μ₃ r (.ok vb) μ₄)
    (h : BinOp.eq.denote va vb = .ok (.bool false)) :
    ∃ σ', σ.narrowNe l r = some σ' ∧ σ'.Describes ρ := by
  unfold narrowNe
  split
  next hw =>
    simp only [Bool.and_eq_true] at hw
    -- both sides are integers, and they differ
    obtain ⟨n, rfl⟩ := int_of_within hw.1 (atom_sound hσ hl)
    obtain ⟨m, rfl⟩ := int_of_within hw.2 (atom_sound hσ hr)
    have hne : n ≠ m := by simpa [BinOp.denote] using h
    have ha : γ (σ.atom l).int n := AVal.mem_int (atom_sound hσ hl)
    have hb : γ (σ.atom r).int m := AVal.mem_int (atom_sound hσ hr)
    -- `l ≠ r` is possible, so `narrowNe` narrows instead of giving `none`
    have hmay := (cmpEq_sound ha hb).2 hne
    rw [ite_eq_left hmay]
    -- the narrowed values still describe `l` and `r`
    have hp := assumeNe_sound ha hb hne
    exact ⟨_, rfl, bind_sound (bind_sound hσ hr (.flat hp.2)) hl (.flat hp.1)⟩
  next => exact ⟨σ, rfl, hσ⟩

theorem narrowLe_sound {l r : Expr} {μ₁ μ₂ μ₃ μ₄ : Store} {n m : Int}
    (hσ : σ.Describes ρ) (hl : Eval ρ μ₁ l (.ok (.int n)) μ₂)
    (hr : Eval ρ μ₃ r (.ok (.int m)) μ₄) (h : n ≤ m) :
    ∃ σ', σ.narrowLe l r = some σ' ∧ σ'.Describes ρ := by
  have ha : γ (σ.atom l).int n := AVal.mem_int (atom_sound hσ hl)
  have hb : γ (σ.atom r).int m := AVal.mem_int (atom_sound hσ hr)
  -- `l ≤ r` is possible, so `narrowLe` narrows instead of giving `none`
  have hmay := (cmpLe_sound ha hb).1 h
  unfold narrowLe
  rw [ite_eq_left hmay]
  -- the narrowed values still describe `l` and `r`
  have hp := assumeLe_sound ha hb h
  exact ⟨_, rfl, bind_sound (bind_sound hσ hr (.flat hp.2)) hl (.flat hp.1)⟩

omit [NumDomain A] in
/-- The parts of a `binop` that gives a value: its two operands and their values. -/
theorem binop_ok {op : BinOp} {a b : Expr} {μ μ' : Store} {v : Value}
    (h : Eval ρ μ (.binop op a b) (.ok v) μ') :
    ∃ va vb μ₁ μ₂ μ₃, Eval ρ μ a (.ok va) μ₁ ∧ Eval ρ μ₂ b (.ok vb) μ₃ ∧
      op.denote va vb = .ok v := by
  generalize hres : Outcome.ok v = res at h
  cases h with
  | binop ha hb => exact ⟨_, _, _, _, _, ha, hb, rfl⟩
  | _ => cases hres

omit [NumDomain A] in
/-- A constant expression evaluates to the value that `intConst` gives. -/
theorem intConst_eval {e : Expr} {k : Int} {μ μ' : Store} {v : Value}
    (hk : intConst e = some k) (h : Eval ρ μ e (.ok v) μ') : v = .int k := by
  induction e generalizing k v μ μ'
  case int n =>
    cases h
    simp only [intConst, Option.some.injEq] at hk
    rw [hk]
  case binop op a b iha ihb =>
    obtain ⟨va, vb, _, _, _, ha, hb, hd⟩ := binop_ok h
    cases op
    case add =>
      simp only [intConst] at hk
      split at hk
      next x y hx hy =>
        cases hk
        cases iha hx ha
        cases ihb hy hb
        simp only [BinOp.denote, Outcome.ok.injEq] at hd
        exact hd.symm
      next => cases hk
    case sub =>
      simp only [intConst] at hk
      split at hk
      next x y hx hy =>
        cases hk
        cases iha hx ha
        cases ihb hy hb
        simp only [BinOp.denote, Outcome.ok.injEq] at hd
        exact hd.symm
      next => cases hk
    all_goals simp [intConst] at hk
  all_goals simp [intConst] at hk

omit [NumDomain A] in
/-- If `e` gives `v`, `unchecked e` gives `v` too. -/
theorem unchecked_eval {e : Expr} {v : Value} {μ μ' : Store}
    (h : Eval ρ μ e (.ok v) μ') : ∃ μ₁ μ₂, Eval ρ μ₁ (unchecked e) (.ok v) μ₂ := by
  unfold unchecked
  split
  next y e1 z c w =>
    split
    next hc =>
      obtain ⟨rfl, hzy⟩ := hc
      -- `e` is `let w = e1 in let z = assert c in w`: `w` is the value of `e1`
      generalize hres : Outcome.ok v = res at h
      cases h with
      | letinErr _ => cases hres
      | letin h1 h2 =>
        cases h2 with
        | letinErr _ => cases hres
        | letin _ h3 =>
          cases h3 with
          | varErr _ => cases hres
          | var hl =>
            cases hres
            have hwz : (w == z) = false := beq_false_of_ne (Ne.symm hzy)
            simp only [List.lookup, hwz, beq_self_eq_true, Option.some.injEq] at hl
            subst hl
            exact ⟨_, _, h1⟩
    next => exact ⟨_, _, h⟩
  next => exact ⟨_, _, h⟩

omit [NumDomain A] in
/-- If `e` gives `n`, the expression of `withOffset e` gives `n` minus the offset. -/
theorem withOffset_eval {e : Expr} {n : Int} {μ μ' : Store}
    (h : Eval ρ μ e (.ok (.int n)) μ') :
    ∃ μ₁ μ₂, Eval ρ μ₁ (withOffset e).1 (.ok (.int (n - (withOffset e).2))) μ₂ := by
  obtain ⟨μ, μ', h⟩ := unchecked_eval h
  unfold withOffset
  dsimp only
  generalize unchecked e = e at h ⊢
  split
  next k hk =>
    cases intConst_eval hk h
    exact ⟨μ, μ, by simpa using Eval.int⟩
  next a b _ =>
    obtain ⟨va, vb, _, _, _, ha, hb, hd⟩ := binop_ok h
    split
    next k hk =>
      cases intConst_eval hk hb
      cases va <;> simp [BinOp.denote] at hd
      case int x =>
        have hx : n - k = x := by omega
        rw [hx]
        exact ⟨_, _, ha⟩
    next k _ hk =>
      cases intConst_eval hk ha
      cases vb <;> simp [BinOp.denote] at hd
      case int y =>
        have hy : n - k = y := by omega
        rw [hy]
        exact ⟨_, _, hb⟩
    next => exact ⟨_, _, by simpa using h⟩
  next a b _ =>
    obtain ⟨va, vb, _, _, _, ha, hb, hd⟩ := binop_ok h
    split
    next k hk =>
      cases intConst_eval hk hb
      cases va <;> simp [BinOp.denote] at hd
      case int x =>
        have hx : n - -k = x := by omega
        rw [hx]
        exact ⟨_, _, ha⟩
    next => exact ⟨_, _, by simpa using h⟩
  next => exact ⟨_, _, by simpa using h⟩

omit [NumDomain A] in
/-- The sides of `cmpSides l r` give values whose difference is the difference of the values
    of `l` and `r`. -/
theorem cmpSides_eval {l r : Expr} {μ₁ μ₂ μ₃ μ₄ : Store} {n m : Int}
    (hl : Eval ρ μ₁ l (.ok (.int n)) μ₂) (hr : Eval ρ μ₃ r (.ok (.int m)) μ₄) :
    ∃ n' m' μa μb μc μd, Eval ρ μa (cmpSides l r).1 (.ok (.int n')) μb ∧
      Eval ρ μc (cmpSides l r).2 (.ok (.int m')) μd ∧ n' - m' = n - m := by
  obtain ⟨_, _, hx⟩ := withOffset_eval hl
  obtain ⟨_, _, hy⟩ := withOffset_eval hr
  unfold cmpSides
  dsimp only
  split
  next k hk =>
    rw [hk] at hx
    cases hx
    exact ⟨_, _, μ₁, μ₁, _, _, Eval.int, hy, by omega⟩
  next k hk _ =>
    rw [hk] at hy
    cases hy
    exact ⟨_, _, _, _, μ₁, μ₁, hx, Eval.int, by omega⟩
  next => exact ⟨_, _, _, _, _, _, hl, hr, rfl⟩

theorem refineLt_sound {l r : Expr} {μ₁ μ₂ μ₃ μ₄ : Store} {n m : Int}
    (hσ : σ.Describes ρ) (hl : Eval ρ μ₁ l (.ok (.int n)) μ₂)
    (hr : Eval ρ μ₃ r (.ok (.int m)) μ₄) (h : n < m) :
    ∃ σ', σ.refineLt l r = some σ' ∧ σ'.Describes ρ := by
  obtain ⟨_, _, _, _, _, _, hl', hr', hd⟩ := cmpSides_eval hl hr
  exact narrowLt_sound hσ hl' hr' (by omega)

theorem refineLe_sound {l r : Expr} {μ₁ μ₂ μ₃ μ₄ : Store} {n m : Int}
    (hσ : σ.Describes ρ) (hl : Eval ρ μ₁ l (.ok (.int n)) μ₂)
    (hr : Eval ρ μ₃ r (.ok (.int m)) μ₄) (h : n ≤ m) :
    ∃ σ', σ.refineLe l r = some σ' ∧ σ'.Describes ρ := by
  obtain ⟨_, _, _, _, _, _, hl', hr', hd⟩ := cmpSides_eval hl hr
  exact narrowLe_sound hσ hl' hr' (by omega)

end AEnv

/-- Every operator but `=` and `<>` needs two integers. -/
theorem denote_ints {op : BinOp} {va vb v : Value} (hop : op ≠ .eq ∧ op ≠ .ne)
    (h : op.denote va vb = .ok v) : ∃ x y, va = .int x ∧ vb = .int y := by
  cases va <;> cases vb
  case int.int x y => exact ⟨x, y, rfl, rfl⟩
  all_goals cases op <;> simp_all [BinOp.denote]

/-- `=` gives a boolean. -/
theorem denote_eq_bool {va vb v : Value} (h : BinOp.eq.denote va vb = .ok v) :
    ∃ r, v = .bool r := by
  cases va <;> cases vb <;> simp only [BinOp.denote] at h
  case int.int => cases h; exact ⟨_, rfl⟩
  case bool.bool => cases h; exact ⟨_, rfl⟩
  case unit.unit => cases h; exact ⟨_, rfl⟩
  all_goals cases h

/-- `<>` gives a boolean, the opposite of what `=` gives. -/
theorem denote_ne {va vb v : Value} (h : BinOp.ne.denote va vb = .ok v) :
    ∃ r, v = .bool r ∧ BinOp.eq.denote va vb = .ok (.bool !r) := by
  cases va <;> cases vb <;> simp only [BinOp.denote] at h
  case int.int => cases h; exact ⟨_, rfl, by simp [BinOp.denote, bne]⟩
  case bool.bool => cases h; exact ⟨_, rfl, by simp [BinOp.denote, bne]⟩
  case unit.unit => cases h; exact ⟨_, rfl, rfl⟩
  all_goals cases h

theorem eqCmp_sound [NumDomain A] {a b : AVal A} {va vb : Value} {r : Bool}
    (ha : a.mem va) (hb : b.mem vb) (h : BinOp.eq.denote va vb = .ok (.bool r)) :
    (r = true → (eqCmp a b).1 = true) ∧ (r = false → (eqCmp a b).2 = true) := by
  cases va <;> cases vb <;> simp only [BinOp.denote] at h
  case int.int x y =>
    cases h
    have hi := cmpEq_sound (AVal.mem_int ha) (AVal.mem_int hb)
    constructor
    · intro hr
      simp [eqCmp, hi.1 (by simpa using hr)]
    · intro hr
      simp [eqCmp, hi.2 (by simpa using hr)]
  case bool.bool x y =>
    cases h
    cases x <;> cases y
    case true.true => simp [eqCmp, AVal.mem_tt ha, AVal.mem_tt hb]
    case true.false => simp [eqCmp, AVal.mem_tt ha, AVal.mem_ff hb]
    case false.true => simp [eqCmp, AVal.mem_ff ha, AVal.mem_tt hb]
    case false.false => simp [eqCmp, AVal.mem_ff ha, AVal.mem_ff hb]
  case unit.unit =>
    cases h
    simp [eqCmp, AVal.mem_unit ha, AVal.mem_unit hb]
  all_goals cases h

theorem mem_ofCmp [NumDomain A] {p : Bool × Bool} {r : Bool}
    (h : (r = true → p.1 = true) ∧ (r = false → p.2 = true)) :
    (ofCmp p : AVal A).mem (.bool r) := by
  cases r
  · exact .flat (h.2 rfl)
  · exact .flat (h.1 rfl)

theorem abinop_sound [NumDomain A] {op : BinOp} {a b : AVal A} {va vb v : Value}
    (ha : a.mem va) (hb : b.mem vb) (h : op.denote va vb = .ok v) :
    (abinop op a b).mem v := by
  cases op
  case eq =>
    obtain ⟨r, rfl⟩ := denote_eq_bool h
    exact mem_ofCmp (eqCmp_sound ha hb h)
  case ne =>
    obtain ⟨r, rfl, he⟩ := denote_ne h
    -- `<>` is `true` exactly when `=` is `false`
    have hc := eqCmp_sound ha hb he
    exact mem_ofCmp ⟨fun hr => hc.2 (by simp [hr]), fun hr => hc.1 (by simp [hr])⟩
  all_goals
    obtain ⟨x, y, rfl, rfl⟩ := denote_ints (by simp) h
    replace ha := AVal.mem_int ha
    replace hb := AVal.mem_int hb
    simp only [BinOp.denote] at h
  case add => cases h; exact .flat (add_sound ha hb)
  case sub => cases h; exact .flat (sub_sound ha hb)
  case mul => cases h; exact .flat (mul_sound ha hb)
  case div =>
    split at h
    next => cases h   -- division by zero: an error
    next hy => cases h; exact .flat (div_sound ha hb hy)
  case mod =>
    split at h
    next => cases h
    next hy => cases h; exact .flat (mod_sound ha hb hy)
  case band => cases h; exact .flat (band_sound ha hb)
  case bor => cases h; exact .flat (bor_sound ha hb)
  case bxor => cases h; exact .flat (bxor_sound ha hb)
  case shl =>
    split at h
    next => cases h   -- a negative amount: an error
    next hy => cases h; exact .flat (shl_sound ha hb (by omega))
  case shr =>
    split at h
    next => cases h
    next hy => cases h; exact .flat (shr_sound ha hb (by omega))
  case lt => cases h; exact AVal.mem_bools (cmpLt_sound ha hb)
  case le => cases h; exact AVal.mem_bools (cmpLe_sound ha hb)
  case gt => cases h; exact AVal.mem_bools (cmpLt_sound hb ha)
  case ge => cases h; exact AVal.mem_bools (cmpLe_sound hb ha)

/-- A square is `≥ 0`. -/
theorem mul_self_nonneg (n : Int) : 0 ≤ n * n := by
  cases Int.le_total 0 n with
  | inl h => exact Int.mul_nonneg h h
  | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem sqInt_sound [NumDomain A] {a : A} {n : Int} (h : γ a n) : γ (sqInt a) (n * n) := by
  have hmul := mul_sound h h
  -- `n * n ≥ 0`, so `n * n` is in what `assumeLe` keeps of `top`
  have hpos := (assumeLe_sound (const_sound (A := A) 0) (top_sound (A := A) (n * n))
    (mul_self_nonneg n)).2
  exact meet_sound hmul hpos

/-- `abinopE` is sound. `hea` and `heb` are the runs of `ea` and `eb`. For `x * x`, they
    give the same value, because they look up the same name. -/
theorem abinopE_sound [NumDomain A] {op : BinOp} {ea eb : Expr} {a b : AVal A}
    {ρ : Env} {μ μ₁ μ₂ : Store} {va vb v : Value}
    (hea : Eval ρ μ ea (.ok va) μ₁) (heb : Eval ρ μ₁ eb (.ok vb) μ₂)
    (ha : a.mem va) (hb : b.mem vb) (h : op.denote va vb = .ok v) :
    (abinopE op ea eb a b).mem v := by
  unfold abinopE
  split
  next x y =>
    split
    next hxy =>
      subst hxy
      -- both sides look up `x`, so they have the same value
      cases hea with
      | var hx =>
        cases heb with
        | var hy =>
          rw [hx] at hy
          cases hy
          obtain ⟨n, m, rfl, hm⟩ := denote_ints (by simp) h
          cases hm
          simp only [BinOp.denote] at h
          cases h
          exact .flat (sqInt_sound (AVal.mem_int ha))
    next => exact abinop_sound ha hb h
  next => exact abinop_sound ha hb h

/-- If `c` evaluates to `b`, `σ.assume c b` is possible and still describes `ρ`. -/
theorem AEnv.assume_sound [NumDomain A] {σ : AEnv A} {ρ : Env} {μ μ' : Store} {c : Expr}
    {b : Bool} (hσ : σ.Describes ρ) (h : Eval ρ μ c (.ok (.bool b)) μ') :
    ∃ σ', σ.assume c b = some σ' ∧ σ'.Describes ρ := by
  induction c generalizing σ b μ μ'
  case binop op l r _ _ =>
    generalize hres : Outcome.ok (.bool b) = res at h
    cases h with
    | binop hl hr =>
      cases op
      -- arithmetic doesn't narrow
      case add | sub | mul | div | mod | band | bor | bxor | shl | shr =>
        exact ⟨σ, by cases b <;> rfl, hσ⟩
      -- `=` and `<>` narrow both when they are `true` and when they are `false`
      case eq =>
        cases b
        · exact narrowNe_sound hσ hl hr hres.symm
        · exact refineEq_sound hσ hl hr hres.symm
      case ne =>
        obtain ⟨r, hr, he⟩ := denote_ne hres.symm
        cases hr
        cases b
        · exact refineEq_sound hσ hl hr he
        · exact narrowNe_sound hσ hl hr he
      -- comparisons: both sides are integers, and `hd` says how they compare
      all_goals
        obtain ⟨x, y, rfl, rfl⟩ := denote_ints (by simp) hres.symm
        cases b <;> simp [BinOp.denote] at hres <;> simp only [assume]
      case lt.true  => exact refineLt_sound hσ hl hr hres
      case lt.false => exact refineLe_sound hσ hr hl (by omega)
      case le.true  => exact refineLe_sound hσ hl hr hres
      case le.false => exact refineLt_sound hσ hr hl (by omega)
      case gt.true  => exact refineLt_sound hσ hr hl hres
      case gt.false => exact refineLe_sound hσ hl hr (by omega)
      case ge.true  => exact refineLe_sound hσ hr hl hres
      case ge.false => exact refineLt_sound hσ hl hr (by omega)
    | _ => cases hres
  -- `if a then t else e`: the way that ran, `t` or `e` after `a`, gives an environment
  case ite a t e iha iht ihe =>
    simp only [assume]
    cases h with
    | ifT ha ht =>
      obtain ⟨σ1, h1, d1⟩ := iha hσ ha
      obtain ⟨σ2, h2, d2⟩ := iht d1 ht
      exact AEnv.joinOpt_describes_l d2 (by simp only [h1, Option.bind_some, h2])
    | ifF ha he =>
      obtain ⟨σ1, h1, d1⟩ := iha hσ ha
      obtain ⟨σ2, h2, d2⟩ := ihe d1 he
      exact AEnv.joinOpt_describes_r d2 (by simp only [h1, Option.bind_some, h2])
  -- a literal gives itself
  case bool c =>
    cases h
    exact ⟨σ, by simp [assume], hσ⟩
  -- any other condition doesn't narrow
  all_goals exact ⟨σ, by cases b <;> rfl, hσ⟩

theorem joinOpt_sound_l [NumDomain A] {a : AVal A} {o : Option (AVal A)} {v : Value}
    (h : a.mem v) : (joinOpt (some a) o).mem v := by
  cases o
  · exact h
  · exact AVal.mem_join_l h

theorem joinOpt_sound_r [NumDomain A] {a : AVal A} {o : Option (AVal A)} {v : Value}
    (h : a.mem v) : (joinOpt o (some a)).mem v := by
  cases o
  · exact h
  · exact AVal.mem_join_r h

/-- A check against `R` and `F` still holds against an `R'` containing `R` and an
    `F'` that is `false` only if `F` is. -/
theorem Checked.mono [NumDomain A] {H : Hints A} {R R' : Flat A} {F F' : Bool}
    (hR : R.sub R') (hF : F' = false → F = false) {σ : AEnv A} {b : Expr}
    {Ps : List (Flat A)} (h : Checked H σ b Ps R F) : Checked H σ b Ps R' F' := by
  induction Ps generalizing σ b with
  | nil =>
    simp only [Checked] at h ⊢
    obtain ⟨r, h1, h2⟩ := h
    exact ⟨r, fun w hw => hR w (h1 w hw), fun h' => h2 (hF h')⟩
  | cons P Ps ih =>
    cases b
    case lam y b' => exact ih h
    -- any other body: `Checked` is `False`
    all_goals simp only [Checked] at h

/-- The summaries of `fun x -> b` for the precondition `P` of `x`, as in `aevalM`, with the
    facts if `r`. -/
def lamSumms [NumDomain A] (H : Hints A) (r : Bool) (σ : AEnv A) (x : Var) (b : Expr)
    (P : Flat A) : List (Summary A) :=
  let σb := (x, AVal.ofFlat P) :: σ
  match b with
  | .lam _ _ =>
    (aevalM false false H (.start r) σb b).sums.map fun T =>
      ⟨P, T.pre :: T.rest, T.res, T.fails, T.raises⟩
  | _ =>
    [⟨P, [], (aevalM false false H (.start r) σb b).flat, mayFailM false false H (.start r) σb b,
      if (false : Bool) then raisesM false false H (.start r) σb b else Flat.bot⟩]

/-- The summaries of `fun x -> b`: those for each precondition of `x` in the hints. -/
theorem aeval_lam_sums [NumDomain A] {H : Hints A} {r : Bool} {σ : AEnv A} {x : Var}
    {b : Expr} :
    (aevalM false false H (.start r) σ (.lam x b)).sums =
      (H.param x :: H.moreParams x).flatMap (lamSumms H r σ x b) := by
  rw [aevalM]
  split
  next S Ss h =>
    simp only [AVal.sums, AVal.summary]
    exact h.symm
  next h =>
    simp only [AVal.sums, AVal.fnV, AVal.ofFlat]
    exact h.symm

/-- If the summaries of `a` start with `S`, its first summary is `S`. -/
theorem AVal.sum_of_sums [NumDomain A] {a : AVal A} {S : Summary A} {Ss : List (Summary A)}
    (h : a.sums = S :: Ss) : a.sum = some S ∧ a.more = Ss := by
  unfold AVal.sums at h
  split at h
  next T hT =>
    cases h
    exact ⟨hT, rfl⟩
  next => cases h

/-- The first summary of `fun x -> b` for `P`: its preconditions are `P :: restPres H b`, and
    `b` passes `Checked` against it. -/
theorem lamSumms_head [NumDomain A] {H : Hints A} {rr : Bool} :
    ∀ (b : Expr) {σ : AEnv A} {x : Var} {P : Flat A}, ∃ S Ss, lamSumms H rr σ x b P = S :: Ss ∧
      S.pre = P ∧ S.rest = restPres H b ∧
      Checked H ((x, AVal.ofFlat P) :: σ) b S.rest S.res S.fails := by
  intro b
  induction b with
  | lam y b' ih =>
    intro σ x P
    -- the first summary of the inner `fun`, with `P` in front
    obtain ⟨T, Ts, hT, hpre, hrest, hchk⟩ := ih (σ := (x, AVal.ofFlat P) :: σ) (x := y)
      (P := H.param y)
    have hsums : (aevalM false false H (.start rr) ((x, AVal.ofFlat P) :: σ) (.lam y b')).sums =
        T :: (Ts ++ (H.moreParams y).flatMap (lamSumms H rr ((x, AVal.ofFlat P) :: σ) y b')) := by
      rw [aeval_lam_sums, List.flatMap_cons, hT]
      rfl
    refine ⟨⟨P, T.pre :: T.rest, T.res, T.fails, T.raises⟩,
      (Ts ++ (H.moreParams y).flatMap (lamSumms H rr ((x, AVal.ofFlat P) :: σ) y b')).map fun T =>
        ⟨P, T.pre :: T.rest, T.res, T.fails, T.raises⟩, ?_, rfl, ?_, ?_⟩
    · simp only [lamSumms, hsums, List.map_cons]
    · simp only [restPres, hpre, hrest]
    · -- checking `fun y -> b'` against it is checking `b'` against `T`
      rw [hpre]
      exact hchk
  -- a body that isn't a `fun`: the result and `fails` are the body's
  | _ =>
    intro σ x P
    exact ⟨_, [], rfl, rfl, rfl, ⟨rr, Flat.sub_refl _, id⟩⟩

/-- The first summary of `fun x -> b`: its preconditions are the first hints, and `b` passes
    `Checked` against it. -/
theorem lam_checked [NumDomain A] {H : Hints A} {rr : Bool} (b : Expr) {σ : AEnv A} {x : Var} :
    ∃ S, (aevalM false false H (.start rr) σ (.lam x b)).sum = some S ∧
      S.pre = H.param x ∧ S.rest = restPres H b ∧
      Checked H (bodyEnv [] (fun _ => S) x S.pre σ) b S.rest S.res S.fails := by
  obtain ⟨S, Ss, hS, hpre, hrest, hchk⟩ := lamSumms_head (H := H) b (σ := σ) (x := x)
    (P := H.param x)
  have hsums : (aevalM false false H (.start rr) σ (.lam x b)).sums =
      S :: (Ss ++ (H.moreParams x).flatMap (lamSumms H rr σ x b)) := by
    rw [aeval_lam_sums, List.flatMap_cons, hS]
    rfl
  refine ⟨S, (AVal.sum_of_sums hsums).1, hpre, hrest, ?_⟩
  simpa [bodyEnv, groupAEnv, hpre] using hchk

/-- Each summary of `fun x -> b` for the precondition `P`: the closure keeps its promises. -/
theorem lamSumms_promises [NumDomain A] {H : Hints A} {rr : Bool} {G : Var × Var × Expr → Summary A} :
    ∀ (b : Expr) {σ : AEnv A} {x : Var} {P : Flat A},
      ∀ T ∈ lamSumms H rr σ x b P, Promises H σ G [] x b T := by
  intro b
  induction b with
  | lam y b' ih =>
    intro σ x P T hT
    -- `T` puts `P` in front of a summary `T'` of the inner `fun`
    simp only [lamSumms, List.mem_map] at hT
    obtain ⟨T', hT', rfl⟩ := hT
    rw [aeval_lam_sums, List.mem_flatMap] at hT'
    obtain ⟨P', _, hT'⟩ := hT'
    obtain ⟨S₀, hP, hPs, hR, hF, hchk⟩ := ih (σ := (x, AVal.ofFlat P) :: σ) T' hT'
    refine ⟨⟨P, S₀.pre :: S₀.rest, S₀.res, S₀.fails, S₀.raises⟩, Flat.sub_refl _, ⟨hP, hPs⟩,
      hR, hF, ?_⟩
    simpa [Checked, bodyEnv, groupAEnv] using hchk
  -- a body that isn't a `fun`: the result and `fails` are the body's
  | _ =>
    intro σ x P T hT
    simp only [lamSumms, List.mem_singleton] at hT
    subst hT
    refine ⟨_, Flat.sub_refl _, Flat.subs_refl _, Flat.sub_refl _, id, ?_⟩
    simp only [Checked, bodyEnv, groupAEnv, List.map_nil, List.nil_append]
    exact ⟨rr, Flat.sub_refl _, id⟩

/-- The summaries of `fun x -> b` (`AVal.sums`): the closure keeps their promises. -/
theorem lam_sums [NumDomain A] {H : Hints A} {rr : Bool} {σ : AEnv A} {x : Var} {b : Expr}
    {G : Var × Var × Expr → Summary A} :
    ∀ T ∈ (aevalM false false H (.start rr) σ (.lam x b)).sums, Promises H σ G [] x b T := by
  intro T hT
  rw [aeval_lam_sums, List.mem_flatMap] at hT
  obtain ⟨P, _, hT⟩ := hT
  exact lamSumms_promises b T hT

/-- The other summaries of `fun x -> b` (`AVal.more`): the closure keeps their promises. -/
theorem lam_more [NumDomain A] {H : Hints A} {rr : Bool} {σ : AEnv A} {x : Var} {b : Expr}
    {G : Var × Var × Expr → Summary A} :
    ∀ T ∈ (aevalM false false H (.start rr) σ (.lam x b)).more, Promises H σ G [] x b T := by
  intro T hT
  obtain ⟨S, hS, _⟩ := lam_checked (H := H) (rr := rr) b (σ := σ) (x := x)
  apply lam_sums (rr := rr)
  simp only [AVal.sums, hS]
  exact List.mem_cons_of_mem S hT

/-- `b` passes the checks against its own analysis. -/
theorem checked_last [NumDomain A] {H : Hints A} {rr : Bool} {σ : AEnv A} {b : Expr} :
    Checked H σ b (restPres H b) (lastRes H σ b rr) (lastFails H σ b rr) := by
  cases b
  case lam y b' =>
    obtain ⟨T, hT, hpre, hrest, hchk⟩ := lam_checked (H := H) (rr := rr) b' (σ := σ) (x := y)
    simp only [lastRes, lastFails, lastResOf, lastFailsOf, Expr.isLam, hT, Option.map_some, Option.getD_some,
      ↓reduceIte, restPres]
    rw [← hpre, ← hrest]
    exact hchk
  all_goals
    simp only [lastRes, lastFails, lastResOf, lastFailsOf, Expr.isLam, restPres, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rr, Flat.sub_refl _, id⟩

/-- Called on an argument in `T.pre`, `fun x -> fun y -> b'` gives a closure that keeps the
    promises of `T.next`. -/
theorem next_promises [NumDomain A] {H : Hints A} {G : Var × Var × Expr → Summary A}
    {σ : AEnv A} {s : Group} {x y : Var} {b' : Expr} {ρ' : Env} {va : Value} {aa : AVal A}
    {T T' : Summary A} (hT : Promises H σ G s x (.lam y b') T) (hd : σ.Describes ρ')
    (hB : σ.Bound ρ') (hgrp : GroupChecked H s G σ) (ha : aa.mem va)
    (hpre : aa.flat.leq T.pre = true) (hnext : T.next = some T') :
    ∃ σ' : AEnv A, Promises H σ' G [] y b' T' ∧ σ'.Describes (callEnv s x ρ' va) ∧
      σ'.Bound (callEnv s x ρ' va) ∧ GroupChecked H [] G σ' := by
  obtain ⟨S₀, hP, hPs, hR, hF, hchk⟩ := hT
  -- the argument meets `T.pre`, so the precondition `S₀.pre` the body was checked with
  have hv := hP va (Flat.mem_leq (AVal.mem_flat ha) hpre)
  refine ⟨bodyEnv s G x S₀.pre σ, ?_, AEnv.Describes.body hd hB hgrp hv, AEnv.Bound.body hB,
    GroupChecked.nil⟩
  unfold Summary.next at hnext
  split at hnext
  next => cases hnext   -- `T` has one parameter only
  next Q Qs hrest =>
    cases hnext
    -- `S₀` has the next parameters too
    rw [hrest] at hPs
    cases h0 : S₀.rest with
    | nil =>
      rw [h0] at hPs
      exact hPs.elim
    | cons Q₀ Qs₀ =>
      rw [h0] at hPs hchk
      refine ⟨⟨Q₀, Qs₀, S₀.res, S₀.fails, S₀.raises⟩, hPs.1, hPs.2, hR, hF, ?_⟩
      -- checking `fun y -> b'` against `Q₀ :: Qs₀` is checking `b'` with `y` in `Q₀`
      simpa [Checked, bodyEnv, groupAEnv] using hchk

/-- `apply` describes the value of a call whose body evaluates to `v` (`hev`).
    `hb` says `aeval` describes `v` (induction hypothesis). -/
theorem apply_sound [NumDomain A] {af aa : AVal A} {s : Group} {x : Var}
    {b : Expr} {ρ' : Env} {va v : Value} {μ μ' : Store}
    (hf : af.mem (.clos s x b ρ')) (ha : aa.mem va)
    (hev : Eval (callEnv s x ρ' va) μ b (.ok v) μ')
    (hb : ∀ (H : Hints A) (σ : AEnv A), σ.Describes (callEnv s x ρ' va) →
      σ.Bound (callEnv s x ρ' va) → ∀ r, (aevalM false false H (.start r) σ b).mem v) :
    (apply false af aa).mem v := by
  unfold apply
  split
  next S Ss hfilt =>
    -- the summaries the call uses: those whose precondition contains the argument
    have hused : ∀ T ∈ S :: Ss, T ∈ af.sums ∧ af.fn = false ∧ aa.flat.leq T.pre = true := by
      intro T hT
      rw [← hfilt] at hT
      cases hfn : af.fn
      · simp only [hfn, Bool.not_false, Bool.or_true, ↓reduceIte, AVal.usedSums,
          List.mem_filter] at hT
        exact ⟨hT.1, rfl, hT.2⟩
      · simp [hfn] at hT
    obtain ⟨hS, hfn, hpre⟩ := hused S (List.mem_cons_self ..)
    -- "any closure" is impossible, since `af.fn = false`
    have hflat : af.toFlat.mem (.clos s x b ρ') → False := fun h => by
      simp [Flat.mem, hfn] at h
    obtain ⟨H, G, hall⟩ := AVal.mem_promises hf hflat
    obtain ⟨σ, hpro, hd, hB, hgrp⟩ := hall S hS
    split
    next hrest =>
      -- no more parameters: the body was checked against `S₀.res`
      obtain ⟨S₀, hP, hPs, hR, _, hchk⟩ := hpro
      have hv := hP va (Flat.mem_leq (AVal.mem_flat ha) hpre)
      have hd' := AEnv.Describes.body (x := x) hd hB hgrp hv
      have h0 : S₀.rest = [] := by
        rw [hrest] at hPs
        cases h : S₀.rest with
        | nil => rfl
        | cons _ _ => rw [h] at hPs; exact hPs.elim
      rw [h0] at hchk
      simp only [Checked] at hchk
      obtain ⟨r, hres, _⟩ := hchk
      exact .flat (hR v (hres v (AVal.mem_flat (hb H _ hd' (AEnv.Bound.body hB) r))))
    next P Ps hrest =>
      -- more parameters: the body is a `fun`, whose value is the closure for them
      cases b
      case lam y b' =>
        cases hev
        have hnext : S.next = some ⟨P, Ps, S.res, S.fails, S.raises⟩ := by
          simp [Summary.next, hrest]
        obtain ⟨σ', ⟨S₀, hP, hPs, hR, hF, hchk⟩, hd', hB', hgrp'⟩ :=
          next_promises hpro hd hB hgrp ha hpre hnext
        -- the other summaries: one for each other summary `T` that the call uses
        have hex : ∀ T' : Summary A, ∃ σ'' : AEnv A, T' ∈ Ss.filterMap Summary.next →
            Promises H σ'' G [] y b' T' ∧ σ''.Describes (callEnv s x ρ' va) ∧
              σ''.Bound (callEnv s x ρ' va) ∧ GroupChecked H [] G σ'' := by
          intro T'
          by_cases hT' : T' ∈ Ss.filterMap Summary.next
          · obtain ⟨T, hT, hTn⟩ := List.mem_filterMap.1 hT'
            obtain ⟨hTs, _, hTpre⟩ := hused T (List.mem_cons_of_mem S hT)
            obtain ⟨σT, hproT, hdT, hBT, hgrpT⟩ := hall T hTs
            obtain ⟨σ'', h⟩ := next_promises hproT hdT hBT hgrpT ha hTpre hTn
            exact ⟨σ'', fun _ => h⟩
          · exact ⟨σ, fun h => absurd h hT'⟩
        exact .sum (σm := fun T' => (hex T').choose) (S₀ := S₀) H σ' G rfl hP hPs hR hF hd'
          hB' hchk hgrp' (fun T' hT' => ((hex T').choose_spec hT').1)
          (fun T' hT' => ((hex T').choose_spec hT').2.1)
          (fun T' hT' => ((hex T').choose_spec hT').2.2.1)
          (fun T' hT' => ((hex T').choose_spec hT').2.2.2)
      -- a body that isn't a `fun` can't have more parameters
      all_goals
        obtain ⟨S₀, _, hPs, _, _, hchk⟩ := hpro
        rw [hrest] at hPs
        cases h0 : S₀.rest with
        | nil => rw [h0] at hPs; exact hPs.elim
        | cons _ _ => rw [h0] at hchk; exact hchk.elim
  next =>
    split
    next => exact AVal.mem_top _
    next hno =>
      -- `af` has no summary and is not "any function": it has no closure
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none] at hno
      cases hf with
      | flat h => simp [Flat.mem, hno.1] at h
      | list _ hm _ => exact hm.elim
      | sum _ _ _ hS => simp [hno.2] at hS

/-- The summary `S` of `let rec f x = b` describes its closure, if `b` was checked against
    `S`, with `f` bound to `S`. -/
theorem summary_mem_single [NumDomain A] {H : Hints A} {σ : AEnv A} {ρ : Env} {f x : Var}
    {b : Expr} {S : Summary A} (hσ : σ.Describes ρ) (hB : σ.Bound ρ)
    (hchk : Checked H (bodyEnv [(f, x, b)] (fun _ => S) x S.pre σ) b S.rest S.res S.fails) :
    (AVal.summary S).mem (.clos [(f, x, b)] x b ρ) :=
  AVal.mem_summary H σ _ (Flat.sub_refl _) (Flat.subs_refl _) (Flat.sub_refl _) id hσ hB hchk
    (GroupChecked.single hchk)

/-- The value of `f` in `let rec f x = b in ...` describes its closure. -/
theorem letrecVal_mem [NumDomain A] {H : Hints A} {rr : Bool} {σ : AEnv A} {ρ : Env} {f x : Var}
    {b : Expr} (hσ : σ.Describes ρ) (hB : σ.Bound ρ) :
    (letrecVal H σ f x b rr).mem (.clos [(f, x, b)] x b ρ) := by
  dsimp only [letrecVal]
  split
  next hholds =>
    -- the summary: the last body's result was checked against the claim
    refine summary_mem_single (H := H) hσ hB ?_
    rw [bodyEnv_self]
    refine Checked.mono (fun w hw => Flat.mem_leq hw hholds) ?_ (checked_last (rr := rr))
    -- if `fails` is `false`, the body was checked assuming that the recursive
    -- calls don't fail, which is this summary
    intro hF
    simp only at hF
    rw [hF]
    exact hF
  next =>
    -- `fnV`: any closure
    exact .flat rfl

/-! ### Mutually recursive functions -/

/-- What the checker says about the body of the function `m = (g, y, c)` of a group, when
    the functions of the group are bound as in `σ` (`bodyInfo`). -/
def memberInfo [NumDomain A] (H : Hints A) (rr : Bool) (σ : AEnv A) (m : Var × Var × Expr) :
    Flat A × Bool × Flat A :=
  let σb := (m.2.1, AVal.ofFlat (H.param m.2.1)) :: σ
  bodyInfo false m.2.2 (aevalM false false H (.start rr) σb m.2.2) (mayFailM false false H (.start rr) σb m.2.2) Flat.bot

/-- The checker's `chainInfoM` is `memberInfo` for each function of the chain. -/
theorem chainInfo_eq [NumDomain A] {H : Hints A} {μ : AState A} {σ : AEnv A} (r : Expr) :
    chainInfoM false false H μ σ r = r.group.1.map (memberInfo H μ.relational σ) := by
  induction r
  case letand g y c r _ ih =>
    rw [chainInfoM, ih]
    simp [Expr.group, memberInfo]
  case letrec =>
    rw [chainInfoM]
    simp [Expr.group, memberInfo]
  all_goals simp [chainInfoM, Expr.group]

/-- `infoAt` finds the element of each function of the group. -/
theorem infoAt_map {α : Type} (g : Var × Var × Expr → α) :
    ∀ {fs : Group} {m : Var × Var × Expr}, m ∈ fs → infoAt fs (fs.map g) m = some (g m)
  | [], _, hm => by cases hm
  | m' :: fs, m, hm => by
    by_cases h : m' = m
    · subst h
      simp [infoAt]
    · have hm' : m ∈ fs := by
        simp only [List.mem_cons] at hm
        exact hm.resolve_left (Ne.symm h)
      have ih := infoAt_map g hm'
      simp only [infoAt] at ih
      simp [infoAt, h, ih]

/-- If `groupF` says that no body of the group may fail, each body doesn't fail, assuming
    that no function of the group fails. -/
theorem groupF_spec [NumDomain A] {H : Hints A} {σ : AEnv A} {fs : Group}
    {info : AEnv A → List (Flat A × Bool × Flat A)} {E : Var × Var × Expr → Flat A}
    (h : groupF H σ fs info E = false) :
    ∀ m ∈ fs, ((infoAt fs (info (claimEnv H σ fs false E)) m).map (·.2.1)).getD true = false := by
  intro m hm
  unfold groupF at h
  simp only [List.any_eq_false] at h
  simpa using h m hm

/-- Each body of the group passes the checks against its claimed summary, if the results
    are in the claimed results (`groupOk`), and if the flag `F` is `false` only when no body
    may fail (`groupF`). -/
theorem groupChecked_of [NumDomain A] {H : Hints A} {rr : Bool} {σ : AEnv A} {fs : Group}
    {info : AEnv A → List (Flat A × Bool × Flat A)} {F : Bool} {E : Var × Var × Expr → Flat A}
    (hinfo : ∀ σ', info σ' = fs.map (memberInfo H rr σ'))
    (hok : groupOk H σ fs info F E = true) (hF : F = false → groupF H σ fs info E = false) :
    GroupChecked H fs (groupClaim H F E) σ := by
  intro m hm
  refine Checked.mono ?_ ?_ (checked_last (rr := rr))
  · -- the result is in the claimed result
    have h := List.all_eq_true.mp hok m hm
    simp only [hinfo, infoAt_map _ hm, Option.map_some, Option.getD_some] at h
    exact fun w hw => Flat.mem_leq hw h
  · -- the flag is `false`: the body doesn't fail, assuming that no function fails
    intro hfails
    have h0 : F = false := hfails
    subst h0
    have h := groupF_spec (hF rfl) m hm
    rw [hinfo, infoAt_map _ hm] at h
    simp only [Option.map_some, Option.getD_some] at h
    exact h

/-- The functions of a group, as the checker binds them (`groupVals`), describe their
    closures. -/
theorem groupVals_describes [NumDomain A] {H : Hints A} {rr : Bool} {σ : AEnv A} {ρ : Env} {fs : Group}
    {info : AEnv A → List (Flat A × Bool × Flat A)} (hσ : σ.Describes ρ) (hB : σ.Bound ρ)
    (hinfo : ∀ σ', info σ' = fs.map (memberInfo H rr σ')) :
    (groupVals false false H σ fs info ++ σ).Describes (groupEnv fs ρ) := by
  let E := groupE false H σ fs info
  let F := groupF H σ fs info E
  let G := groupClaim H F E
  -- each function of the group: its summary, or any closure
  have hm : ∀ m ∈ fs, (if (false || groupOk H σ fs info F E) = true then AVal.summary (G m)
      else AVal.fnV).mem (.clos fs m.2.1 m.2.2 ρ) := by
    intro m hm
    split
    next hok =>
      simp only [Bool.false_or] at hok
      have hgrp : GroupChecked H fs G σ := groupChecked_of hinfo hok id
      exact AVal.mem_summary H σ G (Flat.sub_refl _) (Flat.subs_refl _) (Flat.sub_refl _) id hσ hB
        (hgrp m hm) hgrp
    next => exact .flat rfl
  exact AEnv.Describes.group hσ fs hm

/-- The functions of a group, as the checker binds them, keep `σ` bound in `ρ`. -/
theorem groupVals_bound [NumDomain A] {H : Hints A} {σ : AEnv A} {ρ : Env} {fs : Group}
    {info : AEnv A → List (Flat A × Bool × Flat A)} (hB : σ.Bound ρ) :
    (groupVals false false H σ fs info ++ σ).Bound (groupEnv fs ρ) :=
  AEnv.Bound.group hB fs

/-- The checker's `info` for the group of `letand f x b r` is `memberInfo` for each
    function. -/
theorem letand_info [NumDomain A] {H : Hints A} {rr : Bool} {f x : Var} {b r : Expr} (σ' : AEnv A) :
    (let σb := (x, AVal.ofFlat (H.param x)) :: σ'
     bodyInfo false b (aevalM false false H (.start rr) σb b) (mayFailM false false H (.start rr) σb b)
       (if false = true then raisesM false false H (.start rr) σb b else Flat.bot) ::
       chainInfoM false false H (.start rr) σ' r) =
      (Expr.letand f x b r).group.1.map (memberInfo H rr σ') := by
  simp [chainInfo_eq, Expr.group, memberInfo]

/-- Without `ext`, the environment of the code after a group doesn't depend on the state:
    each body starts with nothing known. -/
theorem letandEnv_any [NumDomain A] {H : Hints A} {μ : AState A} {σ : AEnv A} {f x : Var}
    {b r : Expr} : letandEnv false false H μ σ f x b r = letandEnv false false H (.start μ.relational) σ f x b r := by
  simp [letandEnv, chainInfo_eq]

/-- The environment of the code after a group describes the environment of its
    evaluation (`Eval.letand`). -/
theorem letandEnv_describes [NumDomain A] {H : Hints A} {rr : Bool} {σ : AEnv A} {ρ : Env} {f x : Var}
    {b r : Expr} (hσ : σ.Describes ρ) (hB : σ.Bound ρ) :
    (letandEnv false false H (.start rr) σ f x b r).Describes (groupEnv (Expr.letand f x b r).group.1 ρ) ∧
      (letandEnv false false H (.start rr) σ f x b r).Bound (groupEnv (Expr.letand f x b r).group.1 ρ) :=
  ⟨groupVals_describes hσ hB letand_info, groupVals_bound hB⟩

/-- The code after a group: `aevalAfterM` describes its values. A chain that doesn't end
    with a `letrec` gives `top`. -/
theorem aevalAfter_mem [NumDomain A] {H : Hints A} {μ : AState A} {σ : AEnv A} {v : Value}
    (r : Expr) (h : (aevalM false false H μ σ r.group.2).mem v) :
    (aevalAfterM false false H μ σ r).mem v := by
  induction r
  case letand _ _ _ r _ ih =>
    rw [aevalAfterM]
    exact ih (by simpa [Expr.group] using h)
  case letrec =>
    rw [aevalAfterM]
    simpa [Expr.group] using h
  all_goals
    simp only [aevalAfterM]
    exact AVal.mem_top _

/-! ### Records -/

/-- The fields `r` (from `fieldsM e`) describe the elements of the list `v` that `e` gives:
    if `r = some ws`, `v` has one element per field, each in its `ws[i]`. -/
def FieldsMem [NumDomain A] : Fields A → Value → Prop
  | none, _ => True
  | some ws, v => Flat.memFields (some ws) v.elems

theorem FieldsMem.nil [NumDomain A] : FieldsMem (some ([] : List (Flat A))) .nil := by
  simp [FieldsMem, Value.elems, Flat.memFields]

theorem FieldsMem.cons [NumDomain A] {w : Flat A} {r : Fields A} {va vb : Value}
    (ha : w.mem va) (hb : FieldsMem r vb) : FieldsMem (r.map (w :: ·)) (.cons va vb) := by
  cases r with
  | none => trivial
  | some ws =>
    simp only [FieldsMem, Option.map_some, Value.elems, Flat.memFields]
    exact ⟨ha, hb⟩

/-- A record described by an `AVal` is described by its flags and fields. -/
theorem AVal.mem_record [NumDomain A] {a : AVal A} {vs : List Value}
    (h : a.mem (.record vs)) : a.toFlat.mem (.record vs) := by
  cases h with
  | flat h => exact h
  | list _ hm _ => exact hm.elim   -- a record is not a list

/-- `record fs`, where the list `Expr.ofList fs` gives `v₀`: the record of the elements of
    `v₀`, with the fields `r`. -/
theorem record_mem [NumDomain A] {r : Fields A} {v₀ : Value} (hfs : FieldsMem r v₀) :
    (AVal.recordOf r : AVal A).mem (.record v₀.elems) := by
  apply AVal.mem.flat
  cases r with
  | none => exact Flat.mem_record_any rfl rfl
  | some ws => exact ⟨rfl, hfs⟩

/-- `e.i`, where `e` gives `v₀`: the field `i` of `a`, if `a` knows the fields. -/
theorem field_mem [NumDomain A] {a : AVal A} {v₀ v : Value} {i : Nat} (ha : a.mem v₀)
    (hr : fieldV v₀ i = .ok v) :
    (match a.fields with
      | some ws => AVal.ofFlat (ws[i]?.getD Flat.bot)
      | none => if a.record then AVal.top else AVal.ofFlat Flat.bot).mem v := by
  cases v₀
  case record vs =>
    simp only [fieldV] at hr
    cases hv : vs[i]? with
    | none => simp [hv] at hr
    | some w =>
      simp only [hv, Outcome.ok.injEq] at hr
      subst hr
      have hm := AVal.mem_record ha
      simp only [Flat.mem] at hm
      cases hf : a.fields with
      | none => simp only [hm.1, if_true]; exact AVal.mem_top _
      | some ws =>
        rw [hf] at hm
        obtain ⟨w', hw', hm'⟩ := Flat.memFields_get hm.2 hv
        simp only [hw', Option.getD_some]
        exact .flat hm'
  all_goals simp [fieldV] at hr

/-- `{e with i = w}`, where `e` gives `v₀` and `w` gives `vw`: a record whose fields are
    those of `a`, with the field `i` in `x`. `a` has records, since `e` gives one. -/
theorem setField_mem [NumDomain A] {a x : AVal A} {v₀ vw v : Value} {i : Nat}
    (ha : a.mem v₀) (hx : x.mem vw) (hr : setFieldV v₀ i vw = .ok v) :
    (if a.record then AVal.recordOf (a.fields.map (·.set i x.flat)) else AVal.ofFlat Flat.bot :
      AVal A).mem v := by
  cases v₀
  case record vs =>
    simp only [setFieldV] at hr
    split at hr
    next =>
      simp only [Outcome.ok.injEq] at hr
      subst hr
      have hm := AVal.mem_record ha
      have hrec : a.record = true := hm.1
      simp only [hrec, ↓reduceIte]
      apply AVal.mem.flat
      simp only [Flat.mem] at hm ⊢
      refine ⟨rfl, ?_⟩
      cases hf : a.fields with
      | none => simp [AVal.recordOf, AVal.ofFlat, Flat.memFields]
      | some ws =>
        rw [hf] at hm
        exact Flat.memFields_set hm.2 (AVal.mem_flat hx)
    next => cases hr
  all_goals simp [setFieldV] at hr

/-! ## The facts of the state -/

/-- The sum `(x, ns, d)`, if only on names, is the value of `x` in `ρ`. -/
def SumHolds (ρ : Env) (p : Var × List Node × Int) : Prop :=
  (∀ n ∈ p.2.1, n.noLen = true) → intOf ρ p.1 = sumVal (Term.val ρ) p.2.1 + p.2.2

/-- The facts of `μ` hold in `ρ`, and are only on names and `0`. Its sums hold too. -/
structure AState.RelsHold [NumDomain A] (μ : AState A) (ρ : Env) : Prop where
  facts : ∀ f ∈ μ.rels, f.noLen = true ∧ Relation.holds (Signed.lift (Term.val ρ)) f
  sums : ∀ p ∈ μ.sums, SumHolds ρ p

theorem AState.RelsHold.empty [NumDomain A] {ρ : Env} : (AState.empty : AState A).RelsHold ρ :=
  ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩

theorem AState.RelsHold.start [NumDomain A] {ρ : Env} {r : Bool} :
    (AState.start r : AState A).RelsHold ρ :=
  ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩

/-- Sums that hold give the names of `sumOf` their values (`EnvOk`). -/
theorem envOk_of_sums {ρ : Env} :
    ∀ {l : List (Var × List Node × Int)}, (∀ p ∈ l, SumHolds ρ p) →
      EnvOk ρ ρ (l.map fun (x, s) => (x, some s))
  | [], _ => EnvOk.nil
  | (x, ns, d) :: l, h => by
    intro y
    have ih := envOk_of_sums (fun p hp => h p (List.mem_cons_of_mem _ hp)) y
    by_cases hy : y = x
    · subst hy
      simp only [List.map_cons, List.lookup, beq_self_eq_true]
      exact h _ List.mem_cons_self
    · have hb : (y == x) = false := by simpa using hy
      simpa [List.lookup, hb] using ih

theorem AState.RelsHold.envOk [NumDomain A] {μ : AState A} {ρ : Env} (h : μ.RelsHold ρ) :
    EnvOk ρ ρ μ.sumEnv :=
  envOk_of_sums h.sums

/-- A term has the same value in two environments that agree on its name. -/
theorem Term.val_agree {t : Term} {ρ ρ' : Env}
    (h : ∀ y, t.mentions y = true → ρ'.lookup y = ρ.lookup y) : t.val ρ' = t.val ρ := by
  cases t with
  | var y =>
    simp only [Term.val, intOf]
    rw [h y (by simp [Term.mentions])]
  | _ => rfl

/-- A signed term has the same value in two environments that agree on its name. -/
theorem Signed.val_agree {n : Node} {ρ ρ' : Env}
    (h : ∀ y, n.mentions y = true → ρ'.lookup y = ρ.lookup y) :
    Signed.val (Term.val ρ') n = Signed.val (Term.val ρ) n := by
  simp only [Signed.val]
  rw [Term.val_agree (t := n.t) h]

theorem AState.mem_forgetNames [NumDomain A] {f : Diff Node A} :
    ∀ {μ : AState A} {xs : List Var}, f ∈ (μ.forgetNames xs).rels →
      f ∈ μ.rels ∧ ∀ x ∈ xs, ∀ t ∈ Relation.terms f, t.mentions x = false := by
  intro μ xs
  induction xs generalizing μ with
  | nil => intro h; exact ⟨h, fun _ hx => nomatch hx⟩
  | cons x xs ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih (μ := μ.forgetName x) h
    simp only [AState.forgetName, AState.forgetFacts, AState.rebind, AState.keepAll_eq, List.mem_filter,
      Bool.not_eq_true', List.any_eq_false] at h1
    refine ⟨h1.1, fun y hy t ht => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · simpa using h1.2 t ht
    · exact h2 y hy t ht

theorem AState.mem_forgetNames_sums [NumDomain A] {p : Var × List Node × Int} :
    ∀ {μ : AState A} {xs : List Var}, p ∈ (μ.forgetNames xs).sums →
      p ∈ μ.sums ∧ ∀ x ∈ xs, AState.sumMentions x p = false := by
  intro μ xs
  induction xs generalizing μ with
  | nil => intro h; exact ⟨h, fun _ hx => nomatch hx⟩
  | cons x xs ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih (μ := μ.forgetName x) h
    simp only [AState.forgetName, AState.forgetFacts, AState.rebind, AState.keepAll_eq, List.mem_filter,
      Bool.not_eq_true'] at h1
    refine ⟨h1.1, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h1.2
    · exact h2 y hy

/-- A sum has the same value in two environments that agree on its names. -/
theorem sumVal_agree {ns : List Node} {ρ ρ' : Env}
    (h : ∀ n ∈ ns, ∀ y, n.mentions y = true → ρ'.lookup y = ρ.lookup y) :
    sumVal (Term.val ρ') ns = sumVal (Term.val ρ) ns := by
  unfold sumVal
  rw [List.map_congr_left fun n hn => Signed.val_agree (h n hn)]

/-- A sum holds in an environment that agrees with `ρ` on its names. -/
theorem SumHolds.agree {p : Var × List Node × Int} {ρ ρ' : Env}
    (hag : ∀ y, AState.sumMentions y p = true → ρ'.lookup y = ρ.lookup y) (h : SumHolds ρ p) :
    SumHolds ρ' p := by
  intro hn
  have h1 : intOf ρ' p.1 = intOf ρ p.1 := by
    simp only [intOf]
    rw [hag p.1 (by simp [AState.sumMentions])]
  rw [h1, h hn, sumVal_agree fun n hn y hy => hag y (by
    simp only [AState.sumMentions, Bool.or_eq_true, List.any_eq_true]
    exact Or.inr ⟨n, hn, hy⟩)]

/-- A fact holds in an environment that agrees with `ρ` on the names of its terms. -/
theorem holds_agree [NumDomain A] {f : Diff Node A} {ρ ρ' : Env}
    (hag : ∀ t ∈ Relation.terms f, ∀ y, t.mentions y = true → ρ'.lookup y = ρ.lookup y)
    (h : Relation.holds (Signed.lift (Term.val ρ)) f) :
    Relation.holds (Signed.lift (Term.val ρ')) f := by
  change γ f.d (Signed.val (Term.val ρ') f.a - Signed.val (Term.val ρ') f.b)
  rw [Signed.val_agree (hag f.a (by simp [Relation.terms, Relation.src])),
    Signed.val_agree (hag f.b (by simp [Relation.terms, Relation.dst]))]
  exact h

/-- The facts of `μ` but those about `xs` hold in an environment that agrees with `ρ` on
    the other names. -/
theorem AState.RelsHold.forget [NumDomain A] {μ : AState A} {ρ ρ' : Env} {xs : List Var}
    (h : μ.RelsHold ρ) (hag : ∀ y, y ∉ xs → ρ'.lookup y = ρ.lookup y) :
    (μ.forgetNames xs).RelsHold ρ' := by
  constructor
  · intro f hf
    obtain ⟨hf, hx⟩ := AState.mem_forgetNames hf
    obtain ⟨hn, hh⟩ := h.facts f hf
    exact ⟨hn, holds_agree (fun t ht y hy => hag y fun hyx => by simp [hx y hyx t ht] at hy) hh⟩
  · intro p hp
    obtain ⟨hp, hx⟩ := AState.mem_forgetNames_sums hp
    exact (h.sums p hp).agree fun y hy => hag y fun hyx => by simp [hx y hyx] at hy

/-- `ρ` with `x` bound agrees with `ρ` on the other names. -/
theorem lookup_cons_ne {x y : Var} {v : Value} {ρ : Env} (h : y ∉ [x]) :
    List.lookup y ((x, v) :: ρ) = ρ.lookup y := by
  have : (y == x) = false := by simpa using h
  simp [List.lookup, this]

/-- The facts of `μ` but those about `x` hold once `x` is bound. -/
theorem AState.RelsHold.forgetFacts [NumDomain A] {μ : AState A} {ρ : Env} {x : Var} {v : Value}
    (h : μ.RelsHold ρ) : (μ.forgetFacts x).RelsHold ((x, v) :: ρ) :=
  -- `forgetNames [x]` has the same facts and sums
  have h' := AState.RelsHold.forget (xs := [x]) (ρ' := (x, v) :: ρ) h fun _ hy => lookup_cons_ne hy
  ⟨fun f hf => h'.facts f hf, fun p hp => h'.sums p hp⟩

theorem termFact_sound [NumDomain A] {H : Hints A} {σ : AEnv A} {ρ : Env} {n : Node}
    {f : Diff Node A} (hσ : σ.Describes ρ) (hB : σ.Bound ρ) (ht : n.noLen = true)
    (h : AState.termFact H σ n = some f) : Relation.holds (Signed.lift (Term.val ρ)) f := by
  obtain ⟨t, pos⟩ := n
  cases pos
  · simp [AState.termFact] at h
  cases t with
  | var x =>
    simp only [AState.termFact, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i hw
      cases h
      cases hl : σ.lookup x with
      | none =>
        -- `x` isn't in `σ`: its value is `top`, which isn't only integers
        have hg : σ.get x = AVal.top := by simp [AEnv.get, hl]
        rw [hg] at hw
        obtain ⟨n, hn⟩ := int_of_within hw (AVal.mem_top (.bool true))
        cases hn
      | some a =>
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hB x (by simp [hl]))
        have hm := hσ x v hv
        obtain ⟨n, rfl⟩ := int_of_within hw hm
        change γ (σ.get x).int (Signed.val (Term.val ρ) (Signed.var x) -
          Signed.val (Term.val ρ) Signed.zero)
        simp only [Signed.val, Term.isZero_var, Term.isZero_zero, Signed.var, Signed.zero, ↓reduceIte, Term.val, intOf, hv,
          Option.map_some, Option.getD_some, Value.num, Int.sub_zero, Bool.false_eq_true]
        exact AVal.mem_int hm
    · cases h
  | len x | field x p | fieldLen x p => cases ht
  | zero => simp [AState.termFact] at h

/-- The facts of `μ` connected to the terms `ts` (`AState.linked`) hold and are only on names and `0`. -/
theorem linked_sound [NumDomain A] {μ : AState A} {ρ : Env} {ts : List Node}
    (hμ : μ.RelsHold ρ) :
    ∀ f ∈ μ.linked ts, f.noLen = true ∧ Relation.holds (Signed.lift (Term.val ρ)) f :=
  fun f hf => hμ.facts f (Relation.connected_sub f hf)

/-- The facts of `μ` connected to the terms `ts` (`AState.facts`) hold. -/
theorem facts_sound [NumDomain A] {H : Hints A} {μ : AState A} {σ : AEnv A} {ρ : Env}
    {ts : List Node} (hσ : σ.Describes ρ) (hB : σ.Bound ρ) (hμ : μ.RelsHold ρ)
    (hts : ∀ t ∈ ts, t.noLen = true) :
    Relation.AllHold (Signed.lift (Term.val ρ)) (μ.facts H σ ts) := by
  unfold AState.facts AState.factsIn
  split
  · intro f hf
    cases hf
  · rename_i fs hfs
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact (linked_sound hμ f hf).2
    obtain ⟨t, ht, htf⟩ := List.mem_filterMap.mp hf
    refine termFact_sound hσ hB ?_ htf
    rcases List.mem_append.mp (List.mem_eraseDups.mp ht) with ht | ht
    · exact hts t ht
    · obtain ⟨g, hg, ht⟩ := List.mem_flatMap.mp ht
      have hn := (linked_sound hμ g hg).1
      simp only [Relation.terms, Relation.src, Relation.dst, List.mem_cons, List.not_mem_nil,
        or_false] at ht
      simp only [Diff.noLen, Bool.and_eq_true] at hn
      rcases ht with rfl | rfl
      · exact hn.1
      · exact hn.2

/-- If the facts give `c` with the names of `env` bound (`provesIn`), a run of `c` gives
    `true`. -/
theorem provesIn_sound [NumDomain A] {H : Hints A} {μ : AState A} {σ : AEnv A} {ρ : Env}
    {env : List (Var × Option (List Node × Int))} {c : Expr} {μs μs' : Store} {v : Value}
    (hσ : σ.Describes ρ) (hB : σ.Bound ρ) (hμ : μ.RelsHold ρ) (henv : EnvOk ρ ρ env)
    (hp : μ.provesIn false H σ env c = true) (he : Eval ρ μs c (.ok v) μs') :
    v = .bool true := by
  unfold AState.provesIn at hp
  split at hp
  · rename_i gs hgs
    simp only [Bool.false_or, Bool.and_eq_true, List.all_eq_true] at hp
    obtain ⟨hn, hg⟩ := hp
    have hnl : ∀ g ∈ gs, g.noLen = true := fun g h => by simpa [Goal.noLen] using hn g h
    have hfs := facts_sound (H := H) (ts := gs.flatMap fun g => [g.a, g.b]) hσ hB hμ (by
      intro t ht
      obtain ⟨g, hg, ht⟩ := List.mem_flatMap.mp ht
      have := hnl g hg
      simp only [Goal.noLen, Bool.and_eq_true] at this
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact this.1
      · exact this.2)
    refine exactGoals_sound henv hgs hnl (fun g hgm => ?_) he
    rcases Bool.or_eq_true_iff.mp (hg g hgm) with ht | ht
    · exact Goal.trivial_holds ht
    · obtain ⟨f, hf, hd⟩ := List.any_eq_true.mp ht
      exact Goal.decides_holds hd (Relation.reach_sound hfs f hf)
  · cases hp

/-- If the facts give `c` (`provesOne`), a run of `c` gives `true`. -/
theorem provesOne_sound [NumDomain A] {H : Hints A} {μ : AState A} {σ : AEnv A} {ρ : Env}
    {c : Expr} {μs μs' : Store} {v : Value} (hσ : σ.Describes ρ) (hB : σ.Bound ρ)
    (hμ : μ.RelsHold ρ) (hp : μ.provesOne false H σ c = true) (he : Eval ρ μs c (.ok v) μs') :
    v = .bool true := by
  -- without `ext`, the sums of more terms aren't used
  simp only [AState.provesOne, Bool.false_and, Bool.or_false, Bool.and_eq_true, Bool.or_eq_true] at hp
  rcases hp.2 with hp | ⟨_, hp⟩
  · exact provesIn_sound hσ hB hμ EnvOk.nil hp he
  · exact provesIn_sound hσ hB hμ hμ.envOk hp he

/-- If the facts give `c` (`proves`), a run of `c` gives `true`. -/
theorem proves_sound [NumDomain A] {H : Hints A} {μ : AState A} {σ : AEnv A} {ρ : Env}
    {c : Expr} {μs μs' : Store} {v : Value} (hσ : σ.Describes ρ) (hB : σ.Bound ρ)
    (hμ : μ.RelsHold ρ) (hp : μ.proves false H σ c = true) (he : Eval ρ μs c (.ok v) μs') :
    v = .bool true := by
  induction c generalizing μs μs' v with
  | ite c₁ c₂ c₃ ih₁ ih₂ _ =>
    unfold AState.proves at hp
    split at hp
    · -- `c₁ && c₂`: both parts are true
      rename_i heq
      cases heq
      simp only [Bool.and_eq_true] at hp
      cases he with
      | ifT h1 h2 => exact ih₂ hp.2 h2
      | ifF h1 _ => cases ih₁ hp.1 h1
    · exact provesOne_sound hσ hB hμ hp he
  | _ =>
    unfold AState.proves at hp
    exact provesOne_sound hσ hB hμ hp he

/-- The facts of the branch of `if c` where `c` is `b` hold when `c` gives `b`. -/
theorem assumeRel_sound [NumDomain A] {μ : AState A} {ρ : Env} {c : Expr} {b : Bool}
    {μs μs' : Store} (hμ : μ.RelsHold ρ) (he : Eval ρ μs c (.ok (.bool b)) μs') :
    (μ.assumeRel false c b).RelsHold ρ := by
  refine ⟨fun f hf => ?_, hμ.sums⟩
  simp only [AState.assumeRel, List.mem_append, List.mem_filter] at hf
  rcases hf with ⟨hf, hk⟩ | hf
  · have hn : f.noLen = true := by
      simp only [AState.keeps, Bool.false_or, Bool.and_eq_true] at hk
      exact hk.2
    exact ⟨hn, condFacts_sound he hf hn⟩
  · exact hμ.facts f hf

/-- The facts after `let x = e1` hold when `x` has the value of `e1`. -/
theorem bindLet_sound [NumDomain A] {μ : AState A} {σ : AEnv A} {ρ : Env} {x : Var} {e1 : Expr}
    {μs μs' : Store} {v : Value} (hμ : μ.RelsHold ρ) (he : Eval ρ μs e1 (.ok v) μs') :
    (μ.bindLet false σ x e1).RelsHold ((x, v) :: ρ) := by
  refine ⟨fun f hf => ?_, fun p hp => ?_⟩
  rotate_left
  · rw [AState.bindLet_sums] at hp
    simp only [AState.bindFacts, List.mem_append] at hp
    rcases hp with hp | hp
    · split at hp
      · cases hp
      · cases hp
      · rename_i ns d _ hs
        split at hp
        · rename_i hc
          simp only [List.mem_singleton] at hp
          subst hp
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hc
          intro hn
          have hval := sumOf_eval hs hn hμ.envOk he
          rw [sumVal_agree (ρ := ρ) fun n hn y hy => lookup_cons_ne fun hyx => by
            simp only [List.mem_singleton] at hyx
            subst hyx
            simp [hc.1.2 n hn] at hy]
          simp [intOf, hval]
        · cases hp
    · exact (AState.RelsHold.forgetFacts hμ).sums p hp
  rw [AState.bindLet_rels] at hf
  simp only [AState.bindFacts, Bool.false_eq_true, ↓reduceIte, List.append_nil,
    List.mem_append, List.mem_filter] at hf
  rcases hf with ⟨hf, hk⟩ | hf
  · have hn : f.noLen = true := by
      simp only [AState.keeps, Bool.false_or, Bool.and_eq_true] at hk
      exact hk.2
    refine ⟨hn, ?_⟩
    split at hf
    · rename_i c
      obtain ⟨hf, hx⟩ := List.mem_filter.mp hf
      cases he with
      | assert hc =>
        refine holds_agree (fun t ht y hy => lookup_cons_ne fun hyx => ?_) (condFacts_sound hc hf hn)
        simp only [List.mem_singleton] at hyx
        subst hyx
        simp only [Bool.not_eq_true', List.any_eq_false] at hx
        simp [hx t ht] at hy
    · exact letFacts_sound he hf hn
  · exact (AState.RelsHold.forgetFacts hμ).facts f hf

/-- `L ++ ρ` agrees with `ρ` on the names not in `L`. -/
theorem lookup_append_ne {L ρ : Env} {y : Var} (h : y ∉ L.map (·.1)) :
    (L ++ ρ).lookup y = ρ.lookup y := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hy : (y == p.1) = false := by simpa using h.1
    simp only [List.cons_append, List.lookup, hy]
    exact ih h.2

/-- The environment of a group agrees with `ρ` on the names not in the group. -/
theorem lookup_group_ne {fs : Group} {ρ : Env} {y : Var} (h : y ∉ fs.map (·.1)) :
    (groupEnv fs ρ).lookup y = ρ.lookup y :=
  lookup_append_ne (by simpa [List.map_map] using h)

theorem lookup_map_snd {β : Type} (g : Var → β → β) :
    ∀ {σ : List (Var × β)} {y : Var},
      (σ.map fun p => (p.1, g p.1 p.2)).lookup y = (σ.lookup y).map (g y)
  | [], _ => rfl
  | (x, a) :: σ, y => by
    by_cases h : y = x
    · subst h
      simp [List.lookup]
    · have hyx : (y == x) = false := by simpa using h
      simp only [List.map, List.lookup, hyx]
      exact lookup_map_snd g

theorem shr_half (n : Int) : (2 * n) >>> (1 : Int).toNat = n := by
  rw [Int.shiftRight_eq_div_pow]
  simp

/-- What a fact says of `x` (`bound`) holds of the value `n` of `x`. -/
theorem bound_sound [NumDomain A] {x : Var} {f : Diff Node A} {d : A} {ρ : Env} {n : Int}
    (hx : Term.val ρ (.var x) = n) (hf : Relation.holds (Signed.lift (Term.val ρ)) f)
    (hb : AState.bound x f = some d) : γ d n := by
  change γ f.d (Signed.val (Term.val ρ) f.a - Signed.val (Term.val ρ) f.b) at hf
  simp only [Term.val] at hx
  subst hx
  obtain ⟨a, ⟨t, pos⟩, e⟩ := f
  unfold AState.bound at hb
  unfold AState.boundAt at hb
  split at hb
  · rename_i ht
    simp only at ht
    subst ht
    split at hb
    · rename_i ha
      simp only at ha
      subst ha
      simp only [Option.some.injEq] at hb
      subst hb
      cases pos
      · simp only [Signed.val, Term.isZero_var, Term.isZero_zero, Signed.zero, Bool.false_eq_true, ↓reduceIte, Term.val] at hf ⊢
        rwa [show ∀ m : Int, 0 - -m = m by omega] at hf
      · simp only [Signed.val, Term.isZero_var, Term.isZero_zero, Signed.zero, ↓reduceIte, Term.val] at hf ⊢
        have hs := sub_sound (const_sound 0) hf
        rwa [show ∀ m : Int, 0 - (0 - m) = m by omega] at hs
    split at hb
    · rename_i ha
      simp only at ha
      obtain ⟨rfl, rfl⟩ := ha
      simp only [Option.some.injEq] at hb
      subst hb
      simp only [Signed.val, Term.isZero_var, Signed.var, Bool.false_eq_true, ↓reduceIte, Term.val] at hf
      rw [show ∀ m : Int, m - -m = 2 * m by omega] at hf
      have hlo := shr_sound (sub_sound (const_sound 0) hf) (const_sound 1) (by decide)
      rw [show (0 : Int) - 2 * intOf ρ x = 2 * -intOf ρ x by omega, shr_half] at hlo
      have hhi := shr_sound hf (const_sound 1) (by decide)
      rw [shr_half] at hhi
      refine meet_sound hhi ?_
      have hs := sub_sound (const_sound 0) hlo
      rwa [show ∀ m : Int, 0 - -m = m by omega] at hs
    · cases hb
  · cases hb

/-- Narrowing by facts that hold keeps the value `n` of `x` (`narrow`). -/
theorem foldl_bound [NumDomain A] {x : Var} {ρ : Env} {n : Int} (hx : Term.val ρ (.var x) = n) :
    ∀ {fs : List (Diff Node A)} {d : A}, Relation.AllHold (Signed.lift (Term.val ρ)) fs →
      γ d n → γ (fs.foldl (fun d f => ((AState.bound x f).map (meet d)).getD d) d) n
  | [], _, _, hd => hd
  | f :: fs, d, hfs, hd => by
    rw [List.foldl_cons]
    refine foldl_bound hx (fun g hg => hfs g (List.mem_cons_of_mem _ hg)) ?_
    cases hb : AState.bound x f with
    | none => exact hd
    | some e => exact meet_sound hd (bound_sound hx (hfs f List.mem_cons_self) hb)

/-- If `c` gives `b`, the branch of `if c` where `c` is `b` is taken, in an environment that
    still describes `ρ`. -/
theorem branch_sound [NumDomain A] {H : Hints A} {μ : AState A} {σ : AEnv A} {ρ : Env}
    {c : Expr} {b : Bool} {μs μs' : Store} (hσ : σ.Describes ρ) (hB : σ.Bound ρ)
    (hμ : μ.RelsHold ρ) (he : Eval ρ μs c (.ok (.bool b)) μs') :
    ∃ σ', μ.branch false false H c b σ = some σ' ∧ σ'.Describes ρ ∧ σ'.Bound ρ := by
  obtain ⟨σ1, hs1, hd1⟩ := σ.assume_sound hσ he
  have hb1 := AEnv.assume_bound hB hs1
  have hfs := facts_sound (H := H) (σ := σ1)
    (ts := ((condFacts c b : List (Diff Node A)).filter (false || ·.noLen)).flatMap Relation.terms)
    hd1 hb1 (assumeRel_sound hμ he) (by
      intro t ht
      obtain ⟨f, hf, ht⟩ := List.mem_flatMap.mp ht
      have hn := (List.mem_filter.mp hf).2
      simp only [Bool.false_or, Diff.noLen, Bool.and_eq_true] at hn
      simp only [Relation.terms, Relation.src, Relation.dst, List.mem_cons, List.not_mem_nil,
        or_false] at ht
      rcases ht with rfl | rfl
      · exact hn.1
      · exact hn.2)
  simp only [AState.branch, hs1, Option.bind_some, Bool.false_or, AState.narrowFields_false]
  split
  · exact ⟨σ1, rfl, hd1, hb1⟩
  split
  · exact ⟨σ1, rfl, hd1, hb1⟩
  · split
    · exact (Relation.contradict_sound hfs (Relation.chains_sound hfs) ‹_›).elim
    · refine ⟨_, rfl, ?_, ?_⟩
      · intro y v hv
        have hm := hd1 y v hv
        simp only [AEnv.get] at hm ⊢
        rw [lookup_map_snd]
        revert hm
        cases σ1.lookup y with
        | none => intro _; exact AVal.mem_top (A := A) v
        | some a =>
          intro hm
          simp only [Option.map_some, Option.getD_some] at hm ⊢
          unfold AState.narrow
          split
          · rename_i hw
            obtain ⟨n, rfl⟩ := int_of_within hw hm
            refine .flat (foldl_bound (x := y) (ρ := ρ) (by simp [Term.val, intOf, hv, Value.num])
              (fun f hf => ?_) (AVal.mem_int hm))
            rcases List.mem_append.mp hf with hf | hf
            · exact Relation.reach_sound hfs f hf
            · exact Relation.chains_sound hfs f (List.mem_filter.mp hf).1
          · exact hm
      · intro y hy
        apply hb1 y
        rw [lookup_map_snd] at hy
        simpa using hy

/-- After `e1` gives a value, `μ.afterAssert` is some `σ'` that still describes the run. -/
theorem AState.afterAssert_sound [NumDomain A] {H : Hints A} {μ : AState A} {σ : AEnv A}
    {ρ : Env} {μs μs' : Store} {e1 : Expr} {v : Value} (hσ : σ.Describes ρ) (hB : σ.Bound ρ)
    (hμ : μ.RelsHold ρ) (h : Eval ρ μs e1 (.ok v) μs') :
    ∃ σ', μ.afterAssert false false H σ e1 = some σ' ∧ σ'.Describes ρ ∧ σ'.Bound ρ := by
  cases e1
  case assert c =>
    cases h with
    | assert hc => exact branch_sound hσ hB hμ hc
  all_goals exact ⟨σ, rfl, hσ, hB⟩

/-- Soundness, for any outcome `r`: by induction on the evaluation, so that a call's
    body, whose evaluation is part of the call's, can use the induction hypothesis.
    `fieldsM e` describes the elements of the list that `e` gives (`FieldsMem`). -/
theorem aeval_sound_aux [NumDomain A] {ρ : Env} {μ μ' : Store} {e : Expr} {r : Outcome}
    (h : Eval ρ μ e r μ') :
    ∀ {H : Hints A} {σ : AEnv A} {ν : AState A} {v : Value}, σ.Describes ρ → σ.Bound ρ →
      ν.RelsHold ρ → r = .ok v →
      (aevalM false false H ν σ e).mem v ∧ FieldsMem (fieldsM false false H ν σ e) v := by
  induction h with
  | int => intro H σ ν v hσ hB hν hr; cases hr; exact ⟨.flat (const_sound _), trivial⟩
  | bool => intro H σ ν v hσ hB hν hr; cases hr; exact ⟨AVal.mem_bool _, trivial⟩
  | unit => intro H σ ν v hσ hB hν hr; cases hr; exact ⟨.flat rfl, trivial⟩
  | nil =>
    intro H σ ν v hσ hB hν hr
    cases hr
    exact ⟨.list (e := Flat.bot) rfl trivial (fun _ => rfl), FieldsMem.nil⟩
  | cons _ _ hl iha ihb =>
    intro H σ ν v hσ hB hν hr
    cases hr
    have ha := iha (H := H) hσ hB hν rfl
    have hb := ihb (H := H) hσ hB hν rfl
    exact ⟨AVal.mem_cons ha.1 hb.1 hl, FieldsMem.cons (AVal.mem_flat ha.1) hb.2⟩
  | matchNil _ _ ihs ihn =>
    intro H σ ν v hσ hB hν hr
    -- the list is `[]`, so the `[]` branch is taken
    have hnil : (aevalM false false H ν σ _).mayBeNil = true :=
      AVal.mayBeNil_of_mem (ihs hσ hB hν rfl).1
    simp only [aevalM, hnil, ↓reduceIte]
    exact ⟨joinOpt_sound_l (ihn hσ hB hν hr).1, trivial⟩
  | @matchCons _ _ _ _ _ _ xs x _ _ _ _ _ _ ihs ihc =>
    intro H σ ν v hσ hB hν hr
    -- `x` is in the heads of the list, and `xs` in its tails
    have hs := (ihs (H := H) hσ hB hν rfl).1
    have hd := (hσ.cons (x := x) (AVal.mem_ofFlat (AVal.mem_heads hs))).cons (x := xs)
      (AVal.mem_tails hs)
    -- the list has a first element, so the `::` branch is taken
    have hcons : (aevalM false false H ν σ _).heads.leq Flat.bot = false := AVal.heads_not_bot hs
    simp only [aevalM, hcons, Bool.false_eq_true, ↓reduceIte]
    -- the facts about `x` and `xs` are dropped
    refine ⟨joinOpt_sound_r (ihc hd hB.cons.cons (hν.forget fun y hy => ?_) hr).1, trivial⟩
    have h1 : (y == xs) = false := by simp at hy; simpa using hy.2
    have h2 : (y == x) = false := by simp at hy; simpa using hy.1
    simp [List.lookup, h1, h2]
  | var hx => intro H σ ν v hσ hB hν hr; cases hr; exact ⟨hσ _ _ hx, trivial⟩
  | @lam _ _ x b =>
    intro H σ ν v hσ hB hν hr
    cases hr
    -- without `ext`, the body starts with nothing known
    have hany : aevalM false false H ν σ (.lam x b) =
        aevalM false false H (.start ν.relational) σ (.lam x b) := rfl
    rw [hany]
    -- the body was checked against the summary
    obtain ⟨S, hS, _, _, hchk⟩ := lam_checked (H := H) (rr := ν.relational) b (σ := σ) (x := x)
    refine ⟨?_, trivial⟩
    exact .sum (σm := fun _ => σ) H σ _ hS (Flat.sub_refl _) (Flat.subs_refl _) (Flat.sub_refl _) id hσ hB hchk
      GroupChecked.nil lam_more (fun _ _ => hσ) (fun _ _ => hB)
      (fun _ _ => GroupChecked.nil)
  | app _ _ hbody ihf iha ihb =>
    intro H σ ν v hσ hB hν hr
    cases hr
    refine ⟨?_, trivial⟩
    exact apply_sound (ihf hσ hB hν rfl).1 (iha hσ hB hν rfl).1 hbody
      (fun _ _ hd hb _ => (ihb hd hb AState.RelsHold.start rfl).1)
  | binop hea heb iha ihb =>
    intro H σ ν v hσ hB hν hr
    exact ⟨abinopE_sound hea heb (iha hσ hB hν rfl).1 (ihb hσ hB hν rfl).1 hr, trivial⟩
  | letin h1 _ ih1 ih2 =>
    intro H σ ν v hσ hB hν hr
    obtain ⟨σ', ha, hd, hb⟩ := AState.afterAssert_sound (H := H) hσ hB hν h1
    have hv := (ih2 (H := H) (hd.cons (ih1 (H := H) hσ hB hν rfl).1) hb.cons
      (bindLet_sound (σ := σ) hν h1) hr).1
    simp only [aevalM, AState.first_false, ha, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hv, trivial⟩
  | @letrec f _ _ _ _ _ _ _ _ ih2 =>
    intro H σ ν v hσ hB hν hr
    simp only [aevalM, AState.direct_false, AState.body_false]
    -- the facts about `f` are dropped
    exact ⟨(ih2 (hσ.cons (letrecVal_mem hσ hB)) hB.cons
      (hν.forget (xs := [f]) fun _ hy => lookup_cons_ne hy) hr).1, trivial⟩
  | ifT hc _ ihc iht =>
    intro H σ ν v hσ hB hν hr
    have htt : (aevalM false false H ν σ _).tt = true := AVal.mem_tt (ihc hσ hB hν rfl).1
    obtain ⟨σt, hst, hdt, hbt⟩ := branch_sound (H := H) hσ hB hν hc
    simp only [aevalM, htt, hst, Option.map_some, ↓reduceIte]
    exact ⟨joinOpt_sound_l (iht hdt hbt (assumeRel_sound hν hc) hr).1, trivial⟩
  | ifF hc _ ihc ihe =>
    intro H σ ν v hσ hB hν hr
    have hff : (aevalM false false H ν σ _).ff = true := AVal.mem_ff (ihc hσ hB hν rfl).1
    obtain ⟨σe, hse, hde, hbe⟩ := branch_sound (H := H) hσ hB hν hc
    simp only [aevalM, hff, hse, Option.map_some, ↓reduceIte]
    exact ⟨joinOpt_sound_r (ihe hde hbe (assumeRel_sound hν hc) hr).1, trivial⟩
  | assert | ctor => intro H σ ν v hσ hB hν hr; cases hr; exact ⟨.flat rfl, trivial⟩
  | listLen _ _ => intro H σ ν v hσ hB hν hr; cases hr; exact ⟨.flat (top_sound _), trivial⟩
  | record _ ih =>
    intro H σ ν v hσ hB hν hr
    cases hr
    -- the induction hypothesis on the list `Expr.ofList fs` gives the fields
    have hfs := (ih (H := H) hσ hB hν rfl).2
    rw [fieldsM_ofList] at hfs
    exact ⟨record_mem hfs, trivial⟩
  | field _ ih =>
    intro H σ ν v hσ hB hν hr
    exact ⟨field_mem (ih (H := H) hσ hB hν rfl).1 hr, trivial⟩
  | setField _ _ ihe ihw =>
    intro H σ ν v hσ hB hν hr
    exact ⟨setField_mem (ihe (H := H) hσ hB hν rfl).1 (ihw (H := H) hσ hB hν rfl).1 hr, trivial⟩
  -- the rules giving an error: no value
  | varErr | appNotFn | appErrF | appErrA | letinErr | ifNotBool | ifErr
  | binopErrL | binopErrR | consNotList | consErrL | consErrR | matchNotList | matchErr
  | assertF | assertNotBool | assertErr | ctorErr | raise | raiseNotCtor | raiseErr
  | listLenNotList | listLenErr | recordErr | fieldErr | setFieldErrR
  | setFieldErrV =>
    intro H σ ν v hσ hB hν hr
    cases hr
  | @letand f x b rest ρ _ _ _ _ ih2 =>
    intro H σ ν v hσ hB hν hr
    obtain ⟨hd, hb⟩ := letandEnv_describes (H := H) (f := f) (x := x) (b := b) (r := rest) hσ hB
    -- the facts about the functions of the group are dropped
    have hν' := hν.forget (xs := (Expr.letand f x b rest).group.1.map (·.1))
      (ρ' := groupEnv (Expr.letand f x b rest).group.1 ρ) fun y hy => lookup_group_ne hy
    rw [aevalM_letand, letandEnv_any]
    exact ⟨aevalAfter_mem rest (by simpa [Expr.group] using (ih2 hd hb hν' hr).1), trivial⟩
  -- the expressions not analyzed yet: `top`
  | _ => intro H σ ν v hσ hB hν hr; exact ⟨AVal.mem_top _, trivial⟩

/-- **Soundness**: if `e` evaluates to `v`, `aeval` describes `v`, whatever the
    hints. -/
theorem aeval_sound [NumDomain A] {H : Hints A} {σ : AEnv A} {ρ : Env} {μ μ' : Store}
    {e : Expr} {v : Value} (hσ : σ.Describes ρ) (hB : σ.Bound ρ)
    (h : Eval ρ μ e (.ok v) μ') : (aeval H σ e).mem v :=
  (aeval_sound_aux h hσ hB AState.RelsHold.empty rfl).1

/-- `aeval_sound` for any state whose facts hold. -/
theorem aevalM_sound [NumDomain A] {H : Hints A} {σ : AEnv A} {ν : AState A} {ρ : Env}
    {μ μ' : Store} {e : Expr} {v : Value} (hσ : σ.Describes ρ) (hB : σ.Bound ρ)
    (hν : ν.RelsHold ρ) (h : Eval ρ μ e (.ok v) μ') : (aevalM false false H ν σ e).mem v :=
  (aeval_sound_aux h hσ hB hν rfl).1

/-- If the analysis says that `c` is never `true`, then `assert c` always fails: every run
    of `assert c` from an environment that `σ` describes ends in an error. For a later
    "`assert` always fails" message of `analyze`. -/
theorem assert_always_fails [NumDomain A] {H : Hints A} {σ : AEnv A} {ρ : Env}
    {μ μ' : Store} {c : Expr} {r : Outcome} (hσ : σ.Describes ρ) (hB : σ.Bound ρ)
    (htt : (aeval H σ c).tt = false) (h : Eval ρ μ (.assert c) r μ') : ∃ k, r = .err k := by
  cases h
  case assert hc =>
    have hmem := AVal.mem_tt (aeval_sound (H := H) hσ hB hc)
    rw [htt] at hmem
    contradiction
  case assertF => exact ⟨_, rfl⟩
  case assertNotBool => exact ⟨_, rfl⟩
  case assertErr => exact ⟨_, rfl⟩

/-- A recursive closure of one parameter whose summary was checked against its body
    satisfies it. -/
theorem letrec_sat [NumDomain A] {H : Hints A} {σ : AEnv A} {ρ : Env} {f x : Var}
    {b : Expr} {S : Summary A} (hσ : σ.Describes ρ) (hB : σ.Bound ρ) (hrest : S.rest = [])
    (hchk : Checked H (bodyEnv [(f, x, b)] (fun _ => S) x S.pre σ) b S.rest S.res S.fails) :
    Sat S [(f, x, b)] x b ρ := by
  intro v w μ μ' hv hev
  -- the body is checked in an abstract environment describing the call's
  have hd := AEnv.Describes.body (x := x) hσ hB (GroupChecked.single hchk) hv
  have hchk' := hchk
  rw [hrest] at hchk'
  simp only [Checked] at hchk'
  obtain ⟨r, hres, _⟩ := hchk'
  exact hres w (AVal.mem_flat
    (aeval_sound_aux hev hd (AEnv.Bound.body hB) (AState.RelsHold.start (r := r)) rfl).1)

end Diva.AbsInt
