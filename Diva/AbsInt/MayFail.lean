import Diva.AbsInt.AevalSound

/-!
# Possible errors: soundness (proved)

`mayFail H σ e` (in `Aeval.lean`) says whether `e` may end in an error: division by
zero, a failed `assert`, a type error (like `1 + true`), an unbound variable, or an
exception. `false` means `e` certainly doesn't fail, and `mayFail_sound` proves it.

It uses `aeval` for the values of the parts of `e`. For example, `10 / x` may fail
only if `x` may be `0`. A call may fail unless the function's summary says that its
body doesn't fail, and the argument is in the summary's precondition.
-/

namespace Diva.AbsInt

open AbsDomain NumDomain

variable {A : Type} [NumDomain A]

theorem bool_of_within {a : AVal A} {v : Value} (hw : a.within Flat.anyBool = true)
    (h : a.mem v) : ∃ b, v = .bool b := by
  have hm := within_mem hw h
  cases v
  case bool b => exact ⟨b, rfl⟩
  case int n => exact absurd hm (bot_sound n)
  all_goals simp [Flat.mem, Flat.anyBool, Flat.bools, Flat.bot] at hm

/-- A value that isn't a boolean: `a` doesn't describe only booleans. -/
theorem not_within_bool {a : AVal A} {v : Value} (h : a.mem v) (hv : v.isBool = false) :
    a.within Flat.anyBool = false := by
  cases hw : a.within Flat.anyBool
  · rfl
  · obtain ⟨b, rfl⟩ := bool_of_within hw h
    simp [Value.isBool] at hv

/-- A value that isn't a list: `a` doesn't describe only lists. -/
theorem not_within_list {a : AVal A} {v : Value} (h : a.mem v) (hv : v.isList = false) :
    a.within Flat.listV = false := by
  cases hw : a.within Flat.listV
  · rfl
  · have hm := within_mem hw h
    cases v
    case int n => exact absurd hm (bot_sound n)
    case bool b => cases b <;> simp [Flat.mem, Flat.listV, Flat.bot] at hm
    all_goals simp_all [Flat.mem, Flat.listV, Flat.bot, Value.isList]

theorem opMayFail_sound {op : BinOp} {a b : AVal A} {va vb : Value} {k : Err}
    (ha : a.mem va) (hb : b.mem vb) (h : op.denote va vb = .err k) :
    opMayFail op a b = true := by
  -- if `opMayFail` says no, the operands have the right kinds, so `op` succeeds
  cases hm : opMayFail op a b
  case true => rfl
  case false =>
    cases op
    case eq | ne =>
      simp only [opMayFail, Bool.not_eq_false', Bool.or_eq_true, Bool.and_eq_true] at hm
      rcases hm with ⟨hwa, hwb⟩ | ⟨hwa, hwb⟩
      · obtain ⟨x, rfl⟩ := int_of_within hwa ha
        obtain ⟨y, rfl⟩ := int_of_within hwb hb
        simp [BinOp.denote] at h
      · obtain ⟨x, rfl⟩ := bool_of_within hwa ha
        obtain ⟨y, rfl⟩ := bool_of_within hwb hb
        simp [BinOp.denote] at h
    case div | mod =>
      simp only [opMayFail, Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true] at hm
      obtain ⟨⟨hwa, hwb⟩, hz⟩ := hm
      obtain ⟨x, rfl⟩ := int_of_within hwa ha
      obtain ⟨y, rfl⟩ := int_of_within hwb hb
      -- the error is a division by zero, but `b` can't be `0`
      have hy : y = 0 := by
        simp only [BinOp.denote] at h
        split at h
        · assumption
        · cases h
      subst hy
      have h0 := (cmpEq_sound (AVal.mem_int hb) (const_sound 0)).1 rfl
      simp [h0] at hz
    case shl | shr =>
      simp only [opMayFail, Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true] at hm
      obtain ⟨⟨hwa, hwb⟩, hn⟩ := hm
      obtain ⟨x, rfl⟩ := int_of_within hwa ha
      obtain ⟨y, rfl⟩ := int_of_within hwb hb
      -- the error is a negative amount, but `b` can't be negative
      have hy : y < 0 := by
        simp only [BinOp.denote] at h
        split at h
        · assumption
        · cases h
      have h0 := (cmpLt_sound (AVal.mem_int hb) (const_sound 0)).1 hy
      simp [h0] at hn
    all_goals
      simp only [opMayFail, Bool.not_eq_false', Bool.and_eq_true] at hm
      obtain ⟨x, rfl⟩ := int_of_within hm.1 ha
      obtain ⟨y, rfl⟩ := int_of_within hm.2 hb
      simp [BinOp.denote] at h

/-- A call of something that isn't a closure may fail. -/
theorem callMayFail_notFn {af aa : AVal A} {vf : Value} (hf : af.mem vf)
    (hv : vf.isClos = false) : callMayFail af aa = true := by
  unfold callMayFail
  cases hc : (af.toFlat.leq Flat.bot && af.elems.isNone &&
      match af.sums.find? fun S => aa.flat.leq S.pre with
      | some S => !S.rest.isEmpty || !S.fails
      | none => false)
  · rfl
  · simp only [Bool.and_eq_true] at hc
    cases hf with
    | flat hf =>
      -- `af` describes no value but closures of its summaries
      exact absurd (Flat.mem_leq hf hc.1.1) Flat.not_mem_bot
    | sum =>
      -- a closure
      simp [Value.isClos] at hv
    | list hE _ _ =>
      -- `af` describes no list
      simp [hE] at hc

/-- If the body `b` of a call fails (`hev`), `callMayFail` says the call may fail.
    `hb` says `mayFail` reports `b` may fail (induction hypothesis). -/
theorem callMayFail_sound {af aa : AVal A} {s : Group} {x : Var} {b : Expr}
    {ρ' : Env} {va : Value} {μ μ' : Store} {k : Err} (hf : af.mem (.clos s x b ρ'))
    (ha : aa.mem va) (hev : Eval (callEnv s x ρ' va) μ b (.err k) μ')
    (hb : ∀ (H : Hints A) (σ : AEnv A), σ.Describes (callEnv s x ρ' va) →
      σ.Bound (callEnv s x ρ' va) → ∀ r, mayFail H σ b r = true) :
    callMayFail af aa = true := by
  unfold callMayFail
  cases hc : (af.toFlat.leq Flat.bot && af.elems.isNone &&
      match af.sums.find? fun S => aa.flat.leq S.pre with
      | some S => !S.rest.isEmpty || !S.fails
      | none => false)
  · rfl
  · -- the checks pass for the summary `S` that the call uses
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hbot, _⟩, hcall⟩ := hc
    split at hcall
    next S hfind =>
      have hpre : aa.flat.leq S.pre = true := by simpa using List.find?_some hfind
      have hmore : (!S.rest.isEmpty || !S.fails) = true := hcall
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hmore
      have hflat : af.toFlat.mem (.clos s x b ρ') → False := fun h =>
        absurd (Flat.mem_leq h hbot) Flat.not_mem_bot
      obtain ⟨H, G, hall⟩ := AVal.mem_promises hf hflat
      obtain ⟨σ, ⟨S₀, hP, hPs, _, hF', hchk⟩, hd, hB, hgrp⟩ :=
        hall S (List.mem_of_find?_eq_some hfind)
      have hv := hP va (Flat.mem_leq (AVal.mem_flat ha) hpre)
      cases hrest : S.rest with
      | cons P Ps =>
        -- more parameters: `S₀` has them too, so the body is a `fun`, which
        -- can't fail
        rw [hrest] at hPs
        cases h0 : S₀.rest with
        | nil => rw [h0] at hPs; exact hPs.elim
        | cons P₀ Ps₀ =>
          rw [h0] at hchk
          cases b
          case lam => cases hev
          all_goals simp only [Checked] at hchk
      | nil =>
        -- no more parameters: the body was checked not to fail
        have hF : S.fails = false := by simpa [hrest] using hmore
        have h0 : S₀.rest = [] := by
          rw [hrest] at hPs
          cases h : S₀.rest with
          | nil => rfl
          | cons _ _ => rw [h] at hPs; exact hPs.elim
        rw [h0] at hchk
        simp only [Checked] at hchk
        obtain ⟨r, _, hok⟩ := hchk
        have hok := hok (hF' hF)
        -- but it fails
        have hfail := hb H _ (AEnv.Describes.body (x := x) hd hB hgrp hv)
          (AEnv.Bound.body hB) r
        simp [hok] at hfail
    next => cases hcall   -- no summary contains the argument: the checks don't pass

/-- The code after a group: if it fails, `mayFailAfterM` says it may. A chain that doesn't
    end with a `letrec` may fail. -/
theorem mayFailAfter_true {H : Hints A} {μ : AState A} {σ : AEnv A} (r : Expr)
    (h : mayFailM false false H μ σ r.group.2 = true) : mayFailAfterM false false H μ σ r = true := by
  induction r
  case letand _ _ _ r _ ih =>
    rw [mayFailAfterM]
    exact ih (by simpa [Expr.group] using h)
  case letrec =>
    rw [mayFailAfterM]
    simpa [Expr.group] using h
  all_goals simp only [mayFailAfterM]

/-- If `a.hasField i`, a value of `a` is a record with more than `i` fields. -/
theorem hasField_mem {a : AVal A} {v : Value} {i : Nat} (hf : a.hasField i = true)
    (h : a.mem v) : ∃ vs, v = .record vs ∧ i < vs.length := by
  simp only [AVal.hasField, Bool.and_eq_true] at hf
  obtain ⟨hw, hfs⟩ := hf
  -- `a` describes only records
  have hk := within_mem hw h
  cases v
  case record vs =>
    have hm := AVal.mem_record h
    simp only [Flat.mem] at hm
    cases hfa : a.fields with
    | none => simp [hfa] at hfs
    | some ws =>
      rw [hfa] at hm hfs
      have hl := Flat.memFields_length hm.2
      simp only [decide_eq_true_eq] at hfs
      exact ⟨vs, rfl, by omega⟩
  case int n => exact absurd hk (bot_sound n)
  case bool b => cases b <;> simp [Flat.mem, Flat.bot] at hk
  all_goals simp [Flat.mem, Flat.bot] at hk

/-- If `op` fails on `va` and `vb`, `binopMayFail` says so: a divisor `eb` that the facts
    prove is not `0` can't give a division by `0`. -/
theorem binopMayFail_sound {H : Hints A} {μ : AState A} {σ : AEnv A} {ρ : Env} {op : BinOp}
    {eb : Expr} {a b : AVal A} {va vb : Value} {μs μs' : Store} {k : Err}
    (hσ : σ.Describes ρ) (hB : σ.Bound ρ) (hμ : μ.RelsHold ρ) (ha : a.mem va) (hb : b.mem vb)
    (he : Eval ρ μs eb (.ok vb) μs') (h : op.denote va vb = .err k) :
    μ.binopMayFail false H σ op eb a b = true := by
  unfold AState.binopMayFail
  rw [opMayFail_sound ha hb h, Bool.true_and, Bool.not_eq_true']
  cases hp : ((op == .div || op == .mod) && a.within Flat.ints && b.within Flat.ints &&
      μ.proves false H σ (.binop .ne eb (.int 0))) with
  | false => rfl
  | true =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
    obtain ⟨⟨⟨hop, hwa⟩, hwb⟩, hpr⟩ := hp
    obtain ⟨x, rfl⟩ := int_of_within hwa ha
    obtain ⟨y, rfl⟩ := int_of_within hwb hb
    -- the error is a division by `0`, but the facts prove `eb ≠ 0`
    have hy : y = 0 := by
      rcases hop with rfl | rfl <;> simp only [BinOp.denote] at h <;> split at h <;>
        first | assumption | cases h
    subst hy
    cases proves_sound hσ hB hμ hpr (Eval.binop he Eval.int)

theorem mayFail_sound_aux {ρ : Env} {μ μ' : Store} {e : Expr} {r : Outcome}
    (h : Eval ρ μ e r μ') :
    ∀ {H : Hints A} {σ : AEnv A} {ν : AState A} {k : Err}, σ.Describes ρ → σ.Bound ρ →
      ν.RelsHold ρ → r = .err k → mayFailM false false H ν σ e = true := by
  induction h with
  -- the rules giving a value: no error
  | int | bool | unit | nil | var | lam | cons | assert | ctor | listLen =>
    intro H σ ν k hσ hB hν hr
    cases hr
  | varErr hx =>
    intro H σ ν k hσ hB hν hr
    exact hB.none hx
  | app hf ha hbody _ _ ihb =>
    intro H σ ν k hσ hB hν hr
    cases hr
    simp only [mayFailM, AState.entryFails_false, Bool.false_and, AState.relFails_false, Bool.false_eq_true, or_false,
      Bool.or_eq_true]
    refine Or.inr (callMayFail_sound (aevalM_sound hσ hB hν hf) (aevalM_sound hσ hB hν ha) hbody ?_)
    intro H' σ' hd hb _
    exact ihb (H := H') hd hb AState.RelsHold.start rfl
  | appNotFn hf hv =>
    intro H σ ν k hσ hB hν hr
    simp only [mayFailM, AState.entryFails_false, Bool.false_and, AState.relFails_false, Bool.false_eq_true, or_false,
      Bool.or_eq_true]
    exact Or.inr (callMayFail_notFn (aevalM_sound hσ hB hν hf) hv)
  | appErrF _ ih =>
    intro H σ ν k hσ hB hν hr
    simp only [mayFailM, AState.entryFails_false, Bool.false_and, AState.relFails_false, Bool.false_eq_true, or_false,
      Bool.or_eq_true]
    exact Or.inl (Or.inl (ih hσ hB hν hr))
  | appErrA _ _ _ ih =>
    intro H σ ν k hσ hB hν hr
    simp only [mayFailM, AState.entryFails_false, Bool.false_and, AState.relFails_false, Bool.false_eq_true, or_false,
      Bool.or_eq_true]
    exact Or.inl (Or.inr (ih hσ hB hν hr))
  | letin h1 _ _ ih2 =>
    intro H σ ν k hσ hB hν hr
    simp only [mayFailM, AState.first_false, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
    obtain ⟨σ', ha, hd, hb⟩ := AState.afterAssert_sound (H := H) hσ hB hν h1
    have hf := ih2 (H := H) (hd.cons (aevalM_sound (H := H) hσ hB hν h1)) hb.cons
      (bindLet_sound (σ := σ) hν h1) hr
    simp only [ha]
    exact Or.inr hf
  | letinErr _ ih =>
    intro H σ ν k hσ hB hν hr
    simp only [mayFailM, Bool.or_eq_true]
    exact Or.inl (ih hσ hB hν hr)
  | @letrec f _ _ _ _ _ _ _ _ ih =>
    intro H σ ν k hσ hB hν hr
    simp only [mayFailM, AState.direct_false, AState.body_false]
    -- `f` has the same value as in `aeval`, and the facts about `f` are dropped
    exact ih (hσ.cons (letrecVal_mem hσ hB)) hB.cons
      (hν.forget (xs := [f]) fun _ hy => lookup_cons_ne hy) hr
  | binop ha hb =>
    intro H σ ν k hσ hB hν hr
    simp only [mayFailM, Bool.or_eq_true]
    exact Or.inr (binopMayFail_sound hσ hB hν (aevalM_sound hσ hB hν ha)
      (aevalM_sound hσ hB hν hb) hb hr)
  | binopErrL _ ih =>
    intro H σ ν k hσ hB hν hr
    simp only [mayFailM, Bool.or_eq_true]
    exact Or.inl (Or.inl (ih hσ hB hν hr))
  | binopErrR _ _ _ ih =>
    intro H σ ν k hσ hB hν hr
    simp only [mayFailM, Bool.or_eq_true]
    exact Or.inl (Or.inr (ih hσ hB hν hr))
  | consNotList _ hb hv =>
    intro H σ ν k hσ hB hν hr
    simp [mayFailM, not_within_list (aevalM_sound hσ hB hν hb) hv]
  | consErrL _ ih =>
    intro H σ ν k hσ hB hν hr
    simp only [mayFailM, Bool.or_eq_true]
    exact Or.inl (Or.inl (ih hσ hB hν hr))
  | consErrR _ _ _ ih =>
    intro H σ ν k hσ hB hν hr
    simp only [mayFailM, Bool.or_eq_true]
    exact Or.inl (Or.inr (ih hσ hB hν hr))
  | listLenNotList ha hv =>
    intro H σ ν k hσ hB hν hr
    simp [mayFailM, not_within_list (aevalM_sound hσ hB hν ha) hv]
  | listLenErr _ ih =>
    intro H σ ν k hσ hB hν hr
    simp only [mayFailM, Bool.or_eq_true]
    exact Or.inl (ih hσ hB hν hr)
  | ifT hc _ _ iht =>
    intro H σ ν k hσ hB hν hr
    -- the `then` branch can be taken, and it fails
    have htt : (aevalM false false H ν σ _).tt = true := AVal.mem_tt (aevalM_sound hσ hB hν hc)
    obtain ⟨σt, hst, hdt, hbt⟩ := branch_sound (H := H) hσ hB hν hc
    have hft := iht (H := H) hdt hbt (assumeRel_sound hν hc) hr
    simp [mayFailM, htt, hst, hft]
  | ifF hc _ _ ihe =>
    intro H σ ν k hσ hB hν hr
    have hff : (aevalM false false H ν σ _).ff = true := AVal.mem_ff (aevalM_sound hσ hB hν hc)
    obtain ⟨σe, hse, hde, hbe⟩ := branch_sound (H := H) hσ hB hν hc
    have hfe := ihe (H := H) hde hbe (assumeRel_sound hν hc) hr
    simp [mayFailM, hff, hse, hfe]
  | ifNotBool hc hv =>
    intro H σ ν k hσ hB hν hr
    simp [mayFailM, not_within_bool (aevalM_sound hσ hB hν hc) hv]
  | ifErr _ ih =>
    intro H σ ν k hσ hB hν hr
    simp [mayFailM, ih hσ hB hν hr]
  | matchNil hs _ _ ihn =>
    intro H σ ν k hσ hB hν hr
    -- the list is `[]`, so the `[]` branch can be taken, and it fails
    have hnil : (aevalM false false H ν σ _).mayBeNil = true :=
      AVal.mayBeNil_of_mem (aevalM_sound hσ hB hν hs)
    have hfn := ihn (H := H) hσ hB hν hr
    simp [mayFailM, hnil, hfn]
  | @matchCons _ _ _ _ _ _ xs x _ _ _ _ hs _ _ ihc =>
    intro H σ ν k hσ hB hν hr
    -- the list has a first element, so the `::` branch can be taken, and it fails
    have hv := aevalM_sound (H := H) hσ hB hν hs
    have hcons : (aevalM false false H ν σ _).heads.leq Flat.bot = false := AVal.heads_not_bot hv
    -- `x` is in the heads of the list, and `xs` in its tails
    have hd := (hσ.cons (x := x) (AVal.mem_ofFlat (AVal.mem_heads hv))).cons (x := xs)
      (AVal.mem_tails hv)
    -- the facts about `x` and `xs` are dropped
    have hfc := ihc (H := H) hd hB.cons.cons (hν.forget (xs := [x, xs]) fun y hy => by
      have h1 : (y == xs) = false := by simp at hy; simpa using hy.2
      have h2 : (y == x) = false := by simp at hy; simpa using hy.1
      simp [List.lookup, h1, h2]) hr
    simp [mayFailM, hcons, hfc]
  | matchNotList hs hv =>
    intro H σ ν k hσ hB hν hr
    simp [mayFailM, not_within_list (aevalM_sound hσ hB hν hs) hv]
  | matchErr _ ih =>
    intro H σ ν k hσ hB hν hr
    simp [mayFailM, ih hσ hB hν hr]
  | @assertF _ _ c _ hc =>
    intro H σ ν k hσ hB hν hr
    -- the facts can't give `c`: it is `false`
    have hp : ν.proves false H σ c = false := by
      cases hp : ν.proves false H σ c with
      | false => rfl
      | true => cases proves_sound hσ hB hν hp hc
    simp [mayFailM, AVal.mem_ff (aevalM_sound hσ hB hν hc), hp]
  | assertNotBool hc hv =>
    intro H σ ν k hσ hB hν hr
    simp [mayFailM, not_within_bool (aevalM_sound hσ hB hν hc) hv]
  | assertErr _ ih =>
    intro H σ ν k hσ hB hν hr
    simp [mayFailM, ih hσ hB hν hr]
  | ctorErr _ ih =>
    intro H σ ν k hσ hB hν hr
    exact ih hσ hB hν hr
  | @letand f x b rest ρ _ _ _ _ ih2 =>
    intro H σ ν k hσ hB hν hr
    obtain ⟨hd, hb⟩ := letandEnv_describes (H := H) (f := f) (x := x) (b := b) (r := rest) hσ hB
    -- the facts about the functions of the group are dropped
    have hν' := hν.forget (xs := (Expr.letand f x b rest).group.1.map (·.1))
      (ρ' := groupEnv (Expr.letand f x b rest).group.1 ρ) fun y hy => lookup_group_ne hy
    rw [mayFailM_letand, letandEnv_any]
    exact mayFailAfter_true rest (by simpa [Expr.group] using ih2 hd hb hν' hr)
  | record _ =>
    intro H σ ν k hσ hB hν hr
    -- `record fs` gives a value when its fields do
    cases hr
  | recordErr _ ih =>
    intro H σ ν k hσ hB hν hr
    -- a field fails: `mayFailM` of the list `Expr.ofList fs` says so
    have h := ih (H := H) hσ hB hν hr
    simp only [mayFailM_ofList] at h
    simpa only [mayFail, mayFailM] using h
  | field he =>
    intro H σ ν k hσ hB hν hr
    simp only [mayFailM, Bool.or_eq_true, Bool.not_eq_true']
    refine Or.inr ?_
    -- if `e` has the field, reading it doesn't fail
    cases hf : (aevalM false false H ν σ _).hasField _ with
    | false => rfl
    | true =>
      obtain ⟨vs, rfl, hi⟩ := hasField_mem hf (aevalM_sound hσ hB hν he)
      simp [fieldV, hi] at hr
  | fieldErr _ ih =>
    intro H σ ν k hσ hB hν hr
    simp only [mayFailM, Bool.or_eq_true]
    exact Or.inl (ih hσ hB hν hr)
  | setField he _ =>
    intro H σ ν k hσ hB hν hr
    simp only [mayFailM, Bool.or_eq_true, Bool.not_eq_true']
    refine Or.inr ?_
    -- if `e` has the field, setting it doesn't fail
    cases hf : (aevalM false false H ν σ _).hasField _ with
    | false => rfl
    | true =>
      obtain ⟨vs, rfl, hi⟩ := hasField_mem hf (aevalM_sound hσ hB hν he)
      simp [setFieldV, hi] at hr
  | setFieldErrR _ ih =>
    intro H σ ν k hσ hB hν hr
    simp only [mayFailM, Bool.or_eq_true]
    exact Or.inl (Or.inl (ih hσ hB hν hr))
  | setFieldErrV _ _ _ ih =>
    intro H σ ν k hσ hB hν hr
    simp only [mayFailM, Bool.or_eq_true]
    exact Or.inl (Or.inr (ih hσ hB hν hr))
  -- the expressions not analyzed yet: `mayFail` says `true`
  | _ =>
    intro H σ ν k hσ hB hν hr
    rfl

/-- **Soundness**: if `e` ends in an error, `mayFail` says it may, with or without the facts
    (`rels`). So `false` means that `e` certainly doesn't fail. -/
theorem mayFail_sound {H : Hints A} {σ : AEnv A} {ρ : Env} {μ μ' : Store} {e : Expr}
    {k : Err} {rels : Bool} (hσ : σ.Describes ρ) (hB : σ.Bound ρ) (h : Eval ρ μ e (.err k) μ') :
    mayFail H σ e rels = true :=
  mayFail_sound_aux h hσ hB AState.RelsHold.start rfl

/-- The empty abstract environment describes the empty environment. -/
theorem AEnv.Describes.nil : AEnv.Describes ([] : AEnv A) [] := by
  intro x v hx
  simp [List.lookup] at hx

omit [NumDomain A] in
/-- The empty abstract environment knows no variable. -/
theorem AEnv.Bound.nil : AEnv.Bound ([] : AEnv A) [] := by
  intro x hx
  simp [List.lookup] at hx

/-- **Safety**: a program without free variables that `mayFail` accepts never ends
    in an error, whatever the hints and the starting store. -/
theorem safe {H : Hints A} {e : Expr} {μ μ' : Store} {k : Err} {rels : Bool}
    (hok : mayFail H [] e rels = false) : ¬ Eval [] μ e (.err k) μ' := by
  intro h
  -- if it did, `mayFail` would say `true`
  have hfail := mayFail_sound (H := H) (rels := rels) AEnv.Describes.nil AEnv.Bound.nil h
  rw [hok] at hfail
  cases hfail

end Diva.AbsInt
