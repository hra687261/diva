import Diva.AbsInt.Diff
import Diva.Core.Semantics

/-!
# The facts of differences in a run (proved)

What a fact of the analysis (`Diff Term D`) means in an environment: each term has the value
`Term.val`. The facts that a `let` or a condition gives (`letFacts`, `condFacts`) hold after
it. Only facts without a length (`Diff.noLen`) are covered: the value of a length needs the
store.
-/

namespace Diva

/-- `v` as an integer: `1` or `0` for a boolean, and `0` for the other values. A comparison
    gives a value only on two ints, two booleans or two units, so it gives the same result on
    their numbers (`cmp_num`). -/
def Value.num : Value → Int
  | .int n => n
  | .bool b => if b then 1 else 0
  | _ => 0

namespace AbsInt

open AbsDomain NumDomain

/-- The number of the value of `x` in `ρ` (`Value.num`), or `0`. -/
def intOf (ρ : Env) (x : Var) : Int := ((ρ.lookup x).map Value.num).getD 0

/-- The value of `t` in `ρ` (`Value.num`). A length gets `0`: the proved checker keeps no
    fact on lengths (`Diff.noLen`). -/
def Term.val (ρ : Env) : Term → Int
  | .var x => intOf ρ x
  | .len _ | .zero => 0

/-- The names of `env` (`termOf`) have their values in `ρ`: a name of `env` bound to `t + d`,
    with `t` not a length, is `t + d` in `ρ₀`. A name not in `env` has its value of `ρ₀`. -/
def EnvOk (ρ₀ ρ : Env) (env : List (Var × Option (Term × Int))) : Prop :=
  ∀ y, match env.lookup y with
    | some (some (t, d)) => t.noLen = true → intOf ρ y = t.val ρ₀ + d
    | some none => True
    | none => ρ.lookup y = ρ₀.lookup y

theorem EnvOk.nil {ρ : Env} : EnvOk ρ ρ [] := fun _ => rfl

theorem intOf_of_lookup {ρ : Env} {x : Var} {v : Value} (h : ρ.lookup x = some v) :
    intOf ρ x = v.num := by
  simp [intOf, h]

theorem num_add {va vb v : Value} (h : Outcome.ok v = BinOp.add.denote va vb) :
    v.num = va.num + vb.num := by
  cases va <;> cases vb <;> simp [BinOp.denote] at h
  subst h
  rfl

theorem num_sub {va vb v : Value} (h : Outcome.ok v = BinOp.sub.denote va vb) :
    v.num = va.num - vb.num := by
  cases va <;> cases vb <;> simp [BinOp.denote] at h
  subst h
  rfl

/-- If `e` is `t + d` (`termOf`), with `t` not a length, its value as an integer is the
    value of `t` plus `d`. -/
theorem termOf_eval {e : Expr} :
    ∀ {env : List (Var × Option (Term × Int))} {ρ₀ ρ : Env} {μ μ' : Store} {v : Value}
      {t : Term} {d : Int}, termOf env e = some (t, d) → t.noLen = true → EnvOk ρ₀ ρ env →
      Eval ρ μ e (.ok v) μ' → v.num = t.val ρ₀ + d := by
  induction e with
  | int k =>
    intro env ρ₀ ρ μ μ' v t d h _ _ he
    cases he
    simp only [termOf, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [Value.num, Term.val]
  | var y =>
    intro env ρ₀ ρ μ μ' v t d h ht henv he
    cases he with
    | var hl =>
      have hy := henv y
      simp only [termOf] at h
      revert hy
      cases hlk : env.lookup y with
      | none =>
        intro hy
        rw [hlk] at h
        simp only [Option.getD_none, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [hl] at hy
        simp [Term.val, intOf, ← hy]
      | some o =>
        intro hy
        rw [hlk] at h
        simp only [Option.getD_some] at h
        subst h
        simp only at hy
        rw [← intOf_of_lookup hl]
        exact hy ht
  | len a =>
    intro env ρ₀ ρ μ μ' v t d h ht _ _
    cases a with
    | var y =>
      simp only [termOf] at h
      split at h
      · cases h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        cases ht
    | _ => simp [termOf] at h
  | binop op a b iha ihb =>
    intro env ρ₀ ρ μ μ' v t d h ht henv he
    generalize hres : Outcome.ok v = res at he
    cases he with
    | binopErrL _ => cases hres
    | binopErrR _ _ => cases hres
    | binop ha hb =>
      unfold termOf at h
      split at h
      any_goals (rename_i heq; cases heq; done)
      any_goals (cases h; done)
      all_goals
        rename_i heq
        cases heq
        simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
        obtain ⟨t1, d1, h1, rfl, rfl⟩ := h
      · cases hb
        rw [num_add hres, iha h1 ht henv ha, Value.num]
        omega
      · cases ha
        rw [num_add hres, ihb h1 ht henv hb, Value.num]
        omega
      · cases hb
        rw [num_sub hres, iha h1 ht henv ha, Value.num]
        omega
  | letin y e1 e2 ih1 ih2 =>
    intro env ρ₀ ρ μ μ' v t d h ht henv he
    generalize hres : Outcome.ok v = res at he
    cases he with
    | letinErr _ => cases hres
    | letin h1 h2 =>
      cases hres
      simp only [termOf] at h
      refine ih2 h ht ?_ h2
      intro z
      by_cases hz : z = y
      · subst hz
        simp only [List.lookup, beq_self_eq_true]
        cases h1t : termOf env e1 with
        | none => trivial
        | some p =>
          obtain ⟨t1, d1⟩ := p
          intro ht1
          simp only [intOf, List.lookup, beq_self_eq_true, Option.map_some, Option.getD_some]
          exact ih1 h1t ht1 henv h1
      · have hzy : (z == y) = false := beq_false_of_ne hz
        have hz' := henv z
        simp only [List.lookup, hzy]
        revert hz'
        cases env.lookup z with
        | none => intro hz'; simpa [List.lookup, hzy] using hz'
        | some o =>
          cases o with
          | none => intro _; trivial
          | some p =>
            intro hz' hnl
            rw [← hz' hnl]
            simp [intOf, List.lookup, hzy]
  | _ => intro env ρ₀ ρ μ μ' v t d h; simp [termOf] at h

theorem termOf_val {e : Expr} {ρ : Env} {μ μ' : Store} {v : Value} {t : Term} {d : Int}
    (h : termOf [] e = some (t, d)) (ht : t.noLen = true) (he : Eval ρ μ e (.ok v) μ') :
    v.num = t.val ρ + d :=
  termOf_eval h ht EnvOk.nil he

/-- A comparison gives the same result on the numbers of its values. -/
theorem cmp_num {op : BinOp} {va vb v : Value} (hop : op.isCmp = true)
    (h : Outcome.ok v = op.denote va vb) : Outcome.ok v = op.denote (.int va.num) (.int vb.num) := by
  unfold BinOp.denote at h
  split at h <;> simp_all [BinOp.isCmp, BinOp.denote, Value.num]
  all_goals first | rfl | (rename_i x y; cases x <;> cases y <;> rfl)

theorem val_cons {t : Term} {x : Var} {v : Value} {ρ : Env} (h : t.mentions x = false) :
    t.val ((x, v) :: ρ) = t.val ρ := by
  cases t with
  | var y =>
    simp only [Term.mentions] at h
    simp [Term.val, intOf, List.lookup, h]
  | _ => rfl

variable {D : Type} [NumDomain D]

theorem Diff.le_holds {v : Term → Int} {a b : Term} {k : Int} (h : v a - v b ≤ k) :
    Relation.holds v (Diff.le a b k : Diff Term D) :=
  (assumeLe_sound (top_sound _) (const_sound k) h).1

theorem Diff.eq_holds {v : Term → Int} {a b : Term} {k : Int} (h : v a - v b = k) :
    Relation.holds v (Diff.eq a b k : Diff Term D) := by
  show γ (const k) (v a - v b)
  rw [h]
  exact const_sound k

/-- The facts of `let x = e` hold once `x` has the value of `e`. -/
theorem letFacts_sound {x : Var} {e : Expr} {ρ : Env} {μ μ' : Store} {v : Value}
    (he : Eval ρ μ e (.ok v) μ') {f : Diff Term D} (hf : f ∈ (letFacts x e : List (Diff Term D)))
    (hn : f.noLen = true) : Relation.holds (Term.val ((x, v) :: ρ)) f := by
  unfold letFacts at hf
  split at hf
  · rename_i t d h
    split at hf
    · cases hf
    · rename_i hx
      simp only [List.mem_singleton] at hf
      subst hf
      simp only [Diff.noLen, Diff.eq, Bool.and_eq_true] at hn
      apply Diff.eq_holds
      rw [val_cons (t := t) (by simpa using hx)]
      have hv := termOf_val h hn.2 he
      have hxv : Term.val ((x, v) :: ρ) (.var x) = v.num := by simp [Term.val, intOf, List.lookup]
      omega
  · cases hf

/-! ## Goals -/

/-- `g` holds when the terms have the values `v`. -/
def Goal.holds (v : Term → Int) (g : Goal) : Prop :=
  match g.bound with
  | .le k => v g.a - v g.b ≤ k
  | .eq k => v g.a - v g.b = k
  | .ne k => v g.a - v g.b ≠ k

/-- `g` has no length. -/
def Goal.noLen (g : Goal) : Bool := g.a.noLen && g.b.noLen

theorem Goal.fact_holds {v : Term → Int} {g : Goal} (h : g.holds v) :
    Relation.holds v (g.fact : Diff Term D) := by
  unfold Goal.holds at h
  unfold Goal.fact
  split at h
  · rename_i hb
    rw [hb]
    exact Diff.le_holds h
  · rename_i hb
    rw [hb]
    exact Diff.eq_holds h
  · rename_i k hb
    rw [hb]
    exact (assumeNe_sound (top_sound _) (const_sound k) h).1

theorem Goal.trivial_holds {v : Term → Int} {g : Goal} (h : g.trivial = true) : g.holds v := by
  simp only [Goal.trivial, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hab, hk⟩ := h
  unfold Goal.holds
  rw [hab]
  split <;> simp_all <;> omega

theorem Goal.decides_holds {v : Term → Int} {g : Goal} {f : Diff Term D} (h : g.decides f = true)
    (hf : Relation.holds v f) : g.holds v := by
  simp only [Goal.decides, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ha, hb⟩, hk⟩ := h
  change γ f.d (v f.a - v f.b) at hf
  rw [ha, hb] at hf
  unfold Goal.holds
  split
  · rename_i k hg
    rw [hg] at hk
    refine Classical.byContradiction fun hn => ?_
    have := (cmpLe_sound hf (const_sound k)).2 hn
    simp_all
  · rename_i k hg
    rw [hg] at hk
    refine Classical.byContradiction fun hn => ?_
    have := (cmpEq_sound hf (const_sound k)).2 hn
    simp_all
  · rename_i k hg
    rw [hg] at hk
    intro hn
    have := (cmpEq_sound hf (const_sound k)).1 hn
    simp_all

/-- The goals of `c` when it is `b` hold when `c` gives `b`. -/
theorem condGoals_sound {c : Expr} :
    ∀ {b : Bool} {ρ : Env} {μ μ' : Store}, Eval ρ μ c (.ok (.bool b)) μ' →
      ∀ g ∈ condGoals c b, g.noLen = true → g.holds (Term.val ρ) := by
  induction c with
  | binop op l r =>
    intro b ρ μ μ' he g hg hn
    generalize hres : Outcome.ok (Value.bool b) = res at he
    cases he with
    | binopErrL _ => cases hres
    | binopErrR _ _ => cases hres
    | binop hl hr =>
      unfold condGoals at hg
      split at hg
      · rename_i x d y e hx hy
        split at hg <;> simp only [List.mem_singleton, List.not_mem_nil] at hg
        all_goals
          subst hg
          simp only [Goal.noLen, Bool.and_eq_true] at hn
          have hl' := termOf_val hx (by obtain ⟨_, _⟩ := hn; assumption) hl
          have hr' := termOf_val hy (by obtain ⟨_, _⟩ := hn; assumption) hr
          have hc := cmp_num (by rfl) hres
          simp [BinOp.denote] at hc
          simp only [Goal.holds]
          omega
      · cases hg
  | ite c₁ c₂ c₃ ih₁ ih₂ _ =>
    intro b ρ μ μ' he g hg hn
    unfold condGoals at hg
    split at hg
    · rename_i heq
      cases heq
    · rename_i heq
      cases heq
      rcases List.mem_append.mp hg with hg | hg
      · cases he with
        | ifT h1 _ => exact ih₁ h1 g hg hn
        | ifF _ h2 => cases h2
      · cases he with
        | ifT _ h2 => exact ih₂ h2 g hg hn
        | ifF _ h2 => cases h2
    · simp at hg
  | _ => intro b ρ μ μ' he g hg; simp [condGoals] at hg

/-- The facts of `c` when it is `b` hold when `c` gives `b`. -/
theorem condFacts_sound {c : Expr} {b : Bool} {ρ : Env} {μ μ' : Store}
    (he : Eval ρ μ c (.ok (.bool b)) μ') {f : Diff Term D}
    (hf : f ∈ (condFacts c b : List (Diff Term D))) (hn : f.noLen = true) :
    Relation.holds (Term.val ρ) f := by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  have hgn : g.noLen = true := by
    unfold Goal.fact at hn
    split at hn <;> simpa [Diff.noLen, Diff.le, Diff.eq, Goal.noLen] using hn
  exact Goal.fact_holds (condGoals_sound he g hg hgn)

/-- If the goals of `c` (`exactGoals`) hold, `c` is true. -/
theorem exactGoals_sound {c : Expr} :
    ∀ {gs : List Goal} {ρ : Env} {μ μ' : Store} {v : Value}, exactGoals c = some gs →
      (∀ g ∈ gs, g.noLen = true) → (∀ g ∈ gs, g.holds (Term.val ρ)) →
      Eval ρ μ c (.ok v) μ' → v = .bool true := by
  induction c with
  | binop op l r =>
    intro gs ρ μ μ' v h hn hh he
    generalize hres : Outcome.ok v = res at he
    cases he with
    | binopErrL _ => cases hres
    | binopErrR _ _ => cases hres
    | binop hl hr =>
      simp only [exactGoals] at h
      split at h
      · cases h
      · rename_i hne
        injection h with h
        subst h
        revert hne hn hh
        unfold condGoals
        split
        · rename_i x d y e hx hy
          split
          all_goals
            intro hne hn hh
            first
            | exact absurd rfl hne
            | contradiction
            | have hg := hh _ (List.mem_singleton_self _)
              have hgn := hn _ (List.mem_singleton_self _)
              simp only [Goal.noLen, Bool.and_eq_true] at hgn
              have hl' := termOf_val hx (by obtain ⟨_, _⟩ := hgn; assumption) hl
              have hr' := termOf_val hy (by obtain ⟨_, _⟩ := hgn; assumption) hr
              have hc := cmp_num (by rfl) hres
              simp only [Goal.holds] at hg
              simp [BinOp.denote] at hc
              subst hc
              simp only [Value.bool.injEq, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq, hl', hr']
              omega
        · intro hne
          exact absurd rfl hne
  | ite c₁ c₂ c₃ ih₁ ih₂ _ =>
    intro gs ρ μ μ' v h hn hh he
    unfold exactGoals at h
    split at h
    · rename_i heq
      cases heq
      cases h1 : exactGoals c₁ <;> cases h2 : exactGoals c₂ <;> simp [h1, h2] at h
      subst h
      have hn1 := fun g hg => hn g (List.mem_append_left _ hg)
      have hh1 := fun g hg => hh g (List.mem_append_left _ hg)
      cases he with
      | ifT hc ht =>
        exact ih₂ h2 (fun g hg => hn g (List.mem_append_right _ hg))
          (fun g hg => hh g (List.mem_append_right _ hg)) ht
      | ifF hc _ => cases ih₁ h1 hn1 hh1 hc
    · rename_i heq
      cases heq
    · cases h
  | _ => intro gs ρ μ μ' v h; simp [exactGoals] at h

end AbsInt

end Diva
