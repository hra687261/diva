import Diva.AbsInt.Diff
import Diva.Core.Semantics

/-!
# The facts of differences in a run (proved)

What a fact of the analysis (`Diff Term D`) means in an environment: each term has the value
`Term.val`. The facts that a `let` or a condition gives (`letFacts`, `condFacts`) hold after
it. Only facts on names and `0` (`Diff.noLen`) are covered: the value of a length needs the
store, and that of a field the records.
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

/-- The value of `t` in `ρ` (`Value.num`). A length or a field gets `0`: the proved checker
    keeps no fact on them (`Diff.noLen`). -/
def Term.val (ρ : Env) : Term → Int
  | .var x => intOf ρ x
  | _ => 0

/-! ## Sums of signed terms -/

/-- The sum of the values of `ns`. -/
def sumVal (w : Term → Int) (ns : List Node) : Int := (ns.map (Signed.val w)).sum

theorem sumVal_append {w : Term → Int} {xs ys : List Node} :
    sumVal w (xs ++ ys) = sumVal w xs + sumVal w ys := by
  simp [sumVal, List.map_append, List.sum_append]

theorem sumVal_neg {w : Term → Int} {ns : List Node} :
    sumVal w (ns.map Signed.neg) = -sumVal w ns := by
  induction ns with
  | nil => simp [sumVal]
  | cons n ns ih =>
    simp only [sumVal, List.map_cons, List.sum_cons, List.map_map] at ih ⊢
    rw [Function.comp_def] at ih ⊢
    simp only [Signed.val_neg] at ih ⊢
    omega

/-- A term that links no fact is `zero`, of value `0`. -/
theorem val_of_links {w : Term → Int} {n : Node} (h : n.links = false) :
    Signed.val w n = 0 := by
  obtain ⟨t, pos⟩ := n
  cases t <;> simp_all [Signed.links, Term.links, Signed.val]

theorem sumVal_filter {w : Term → Int} {ns : List Node} :
    sumVal w (ns.filter (·.links)) = sumVal w ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    by_cases hn : n.links = true
    · simp only [List.filter_cons, hn, ↓reduceIte, sumVal, List.map_cons, List.sum_cons] at ih ⊢
      omega
    · have h0 := val_of_links (w := w) (Bool.eq_false_iff.mpr hn)
      simp only [List.filter_cons, hn, Bool.false_eq_true, ↓reduceIte, sumVal, List.map_cons,
        List.sum_cons] at ih ⊢
      omega

/-- The names of `env` (`sumOf`) have their values in `ρ`: a name of `env` bound to a sum
    only on names is that sum in `ρ₀`. A name not in `env` has its value of `ρ₀`. -/
def EnvOk (ρ₀ ρ : Env) (env : List (Var × Option (List Node × Int))) : Prop :=
  ∀ y, match env.lookup y with
    | some (some (ns, d)) =>
      (∀ n ∈ ns, n.noLen = true) → intOf ρ y = sumVal (Term.val ρ₀) ns + d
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

theorem noLen_of_neg {ns : List Node} (h : ∀ n ∈ ns.map Signed.neg, n.noLen = true) :
    ∀ n ∈ ns, n.noLen = true := fun n hn => by
  simpa [Signed.noLen] using h n.neg (List.mem_map_of_mem hn)

/-- If `e` is a sum of signed terms plus `d` (`sumOf`), only on names, its value as an
    integer is the sum of their values plus `d`. -/
theorem sumOf_eval {e : Expr} :
    ∀ {env : List (Var × Option (List Node × Int))} {ρ₀ ρ : Env} {μ μ' : Store} {v : Value}
      {ns : List Node} {d : Int}, sumOf env e = some (ns, d) → (∀ n ∈ ns, n.noLen = true) →
      EnvOk ρ₀ ρ env → Eval ρ μ e (.ok v) μ' → v.num = sumVal (Term.val ρ₀) ns + d := by
  induction e with
  | int k =>
    intro env ρ₀ ρ μ μ' v ns d h _ _ he
    cases he
    simp only [sumOf, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [Value.num, sumVal]
  | var y =>
    intro env ρ₀ ρ μ μ' v ns d h hn henv he
    cases he with
    | var hl =>
      have hy := henv y
      simp only [sumOf] at h
      revert hy
      cases hlk : env.lookup y with
      | none =>
        intro hy
        rw [hlk] at h
        simp only [Option.getD_none, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [hl] at hy
        simp [sumVal, Signed.val, Signed.var, Term.val, intOf, ← hy]
      | some o =>
        intro hy
        rw [hlk] at h
        simp only [Option.getD_some] at h
        subst h
        simp only at hy
        rw [← intOf_of_lookup hl]
        exact hy hn
  | len a =>
    intro env ρ₀ ρ μ μ' v ns d h hn _ _
    cases a with
    | var y =>
      simp only [sumOf] at h
      split at h
      · cases h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [Signed.noLen, Signed.len, Term.noLen] at hn
    | field e i =>
      simp only [sumOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨_, _, _, _, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [Signed.noLen, Term.noLen] at hn
    | _ => simp [sumOf] at h
  | field e i _ =>
    intro env ρ₀ ρ μ μ' v ns d h hn _ _
    simp only [sumOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [Signed.noLen, Term.noLen] at hn
  | binop op a b iha ihb =>
    intro env ρ₀ ρ μ μ' v ns d h hn henv he
    generalize hres : Outcome.ok v = res at he
    cases he with
    | binopErrL _ => cases hres
    | binopErrR _ _ => cases hres
    | binop ha hb =>
      cases op
      all_goals try (simp [sumOf] at h; done)
      · simp only [sumOf, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists,
          Prod.mk.injEq] at h
        obtain ⟨xs, d1, h1, ys, d2, h2, rfl, rfl⟩ := h
        rw [num_add hres, iha h1 (fun n m => hn n (List.mem_append_left _ m)) henv ha,
          ihb h2 (fun n m => hn n (List.mem_append_right _ m)) henv hb, sumVal_append]
        omega
      · simp only [sumOf, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists,
          Prod.mk.injEq] at h
        obtain ⟨xs, d1, h1, ys, d2, h2, rfl, rfl⟩ := h
        rw [num_sub hres, iha h1 (fun n m => hn n (List.mem_append_left _ m)) henv ha,
          ihb h2 (noLen_of_neg fun n m => hn n (List.mem_append_right _ m)) henv hb,
          sumVal_append, sumVal_neg]
        omega
  | letin y e1 e2 ih1 ih2 =>
    intro env ρ₀ ρ μ μ' v ns d h hn henv he
    generalize hres : Outcome.ok v = res at he
    cases he with
    | letinErr _ => cases hres
    | letin h1 h2 =>
      cases hres
      simp only [sumOf] at h
      refine ih2 h hn ?_ h2
      intro z
      by_cases hz : z = y
      · subst hz
        simp only [List.lookup, beq_self_eq_true]
        cases h1t : sumOf env e1 with
        | none => trivial
        | some p =>
          obtain ⟨ns1, d1⟩ := p
          intro hn1
          simp only [intOf, List.lookup, beq_self_eq_true, Option.map_some, Option.getD_some]
          exact ih1 h1t hn1 henv h1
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
  | _ => intro env ρ₀ ρ μ μ' v ns d h; simp [sumOf] at h

/-- After `let y = e1`, the names of `env` and `y`, bound to the sum of `e1` (`sumOf`), have
    their values. -/
theorem EnvOk.cons {env : List (Var × Option (List Node × Int))} {ρ₀ ρ : Env} {y : Var}
    {e1 : Expr} {μ μ' : Store} {v1 : Value} (henv : EnvOk ρ₀ ρ env)
    (h1 : Eval ρ μ e1 (.ok v1) μ') : EnvOk ρ₀ ((y, v1) :: ρ) ((y, sumOf env e1) :: env) := by
  intro z
  by_cases hz : z = y
  · subst hz
    simp only [List.lookup, beq_self_eq_true]
    cases h1t : sumOf env e1 with
    | none => trivial
    | some p =>
      obtain ⟨ns1, d1⟩ := p
      intro hn1
      simp only [intOf, List.lookup, beq_self_eq_true, Option.map_some, Option.getD_some]
      exact sumOf_eval h1t hn1 henv h1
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

theorem sumOf_val {e : Expr} {ρ : Env} {μ μ' : Store} {v : Value} {ns : List Node} {d : Int}
    (h : sumOf [] e = some (ns, d)) (hn : ∀ n ∈ ns, n.noLen = true)
    (he : Eval ρ μ e (.ok v) μ') : v.num = sumVal (Term.val ρ) ns + d :=
  sumOf_eval h hn EnvOk.nil he

theorem termOf_val {e : Expr} {ρ : Env} {μ μ' : Store} {v : Value} {t : Node} {d : Int}
    (h : termOf e = some (t, d)) (ht : t.noLen = true) (he : Eval ρ μ e (.ok v) μ') :
    v.num = Signed.val (Term.val ρ) t + d := by
  unfold termOf at h
  revert h
  cases hs : sumOf [] e with
  | none => simp
  | some p =>
    obtain ⟨ns, d'⟩ := p
    match ns, hs with
    | [], hs =>
      intro h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [sumOf_val hs (by simp) he]
      simp [sumVal, Signed.val, Signed.zero]
    | [t'], hs =>
      intro h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [sumOf_val hs (by simpa using ht) he]
      simp [sumVal]
    | _ :: _ :: _, _ => simp

/-- A comparison gives the same result on the numbers of its values. -/
theorem cmp_num {op : BinOp} {va vb v : Value} (hop : op.isCmp = true)
    (h : Outcome.ok v = op.denote va vb) : Outcome.ok v = op.denote (.int va.num) (.int vb.num) := by
  unfold BinOp.denote at h
  split at h <;> simp_all [BinOp.isCmp, BinOp.denote, Value.num]
  all_goals first | rfl | (rename_i x y; cases x <;> cases y <;> rfl)

theorem val_cons {t : Node} {x : Var} {v : Value} {ρ : Env} (h : t.mentions x = false) :
    Signed.val (Term.val ((x, v) :: ρ)) t = Signed.val (Term.val ρ) t := by
  obtain ⟨t, pos⟩ := t
  cases t with
  | var y =>
    simp only [Signed.mentions, Term.mentions] at h
    simp [Signed.val, Term.val, intOf, List.lookup, h]
  | _ => rfl

theorem pairOf_val {w : Term → Int} {ns : List Node} {x y : Node}
    (h : pairOf ns = some (x, y)) : Signed.val w x - Signed.val w y = sumVal w ns := by
  rw [← sumVal_filter]
  unfold pairOf at h
  generalize ns.filter (·.links) = fs at h ⊢
  match fs, h with
  | [], h =>
    cases h
    simp [sumVal, Signed.val, Signed.zero]
  | [a], h =>
    by_cases hp : a.pos = true
    · simp only [hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [sumVal, Signed.val, Signed.zero]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [Signed.val_neg]
      simp [sumVal, Signed.val, Signed.zero]
  | [a, b], h =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [sumVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Signed.val_neg]
    omega

/-- The terms of the pair are names or `0`: so are those of `ns`. -/
theorem pairOf_noLen {ns : List Node} {x y : Node} (h : pairOf ns = some (x, y))
    (hx : x.noLen = true) (hy : y.noLen = true) : ∀ n ∈ ns, n.noLen = true := by
  intro n hn
  by_cases hl : n.links = true
  · have hm : n ∈ ns.filter (·.links) := List.mem_filter.mpr ⟨hn, hl⟩
    unfold pairOf at h
    generalize ns.filter (·.links) = fs at h hm
    match fs, h, hm with
    | [], _, hm => cases hm
    | [a], h, hm =>
      simp only [List.mem_singleton] at hm
      subst hm
      by_cases hp : n.pos = true
      · simp only [hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hx
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simpa [Signed.noLen] using hy
    | [a, b], h, hm =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact hx
      · simpa [Signed.noLen] using hy
  · obtain ⟨t, pos⟩ := n
    cases t <;> simp_all [Signed.links, Term.links, Signed.noLen, Term.noLen]

/-- The comparison `l op r` inside the `let`s of `env` as `x - y` (`condGoalsIn`): the
    difference of the values of `l` and `r` is the difference of the values of `x` and `y`,
    plus `d - e`. -/
theorem sides_valIn {env : List (Var × Option (List Node × Int))} {l r : Expr} {x y : Node}
    {d e : Int} {ρ₀ ρ : Env} {μ₁ μ₂ μ₃ : Store} {va vb : Value} (henv : EnvOk ρ₀ ρ env)
    (h : ((sumOf env l).bind fun (xs, d) => (sumOf env r).bind fun (ys, e) =>
        (pairOf (xs ++ ys.map Signed.neg)).map fun (x, y) => (x, y, d, e)) = some (x, y, d, e))
    (hx : x.noLen = true) (hy : y.noLen = true) (hl : Eval ρ μ₁ l (.ok va) μ₂)
    (hr : Eval ρ μ₂ r (.ok vb) μ₃) :
    va.num - vb.num = Signed.val (Term.val ρ₀) x - Signed.val (Term.val ρ₀) y + d - e := by
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
  obtain ⟨xs, d', hsl, ys, e', hsr, x', y', hp, rfl, rfl, rfl, rfl⟩ := h
  have hall := pairOf_noLen hp hx hy
  have hvl := sumOf_eval hsl (fun n hn => hall n (List.mem_append_left _ hn)) henv hl
  have hvr := sumOf_eval hsr (fun n hn => by
    have := hall n.neg (List.mem_append_right _ (List.mem_map_of_mem hn))
    simpa [Signed.noLen] using this) henv hr
  have hpv := pairOf_val (w := Term.val ρ₀) hp
  rw [sumVal_append, sumVal_neg] at hpv
  omega

/-- The comparison `l op r` as `x - y` (`condGoals`): the difference of the values of `l` and
    `r` is the difference of the values of `x` and `y`, plus `d - e`. -/
theorem sides_val {l r : Expr} {x y : Node} {d e : Int} {ρ : Env} {μ₁ μ₂ μ₃ : Store}
    {va vb : Value}
    (h : ((sumOf [] l).bind fun (xs, d) => (sumOf [] r).bind fun (ys, e) =>
        (pairOf (xs ++ ys.map Signed.neg)).map fun (x, y) => (x, y, d, e)) = some (x, y, d, e))
    (hx : x.noLen = true) (hy : y.noLen = true) (hl : Eval ρ μ₁ l (.ok va) μ₂)
    (hr : Eval ρ μ₂ r (.ok vb) μ₃) :
    va.num - vb.num = Signed.val (Term.val ρ) x - Signed.val (Term.val ρ) y + d - e :=
  sides_valIn EnvOk.nil h hx hy hl hr

variable {D : Type} [NumDomain D]

theorem Diff.le_holds {w : Term → Int} {a b : Node} {k : Int}
    (h : Signed.val w a - Signed.val w b ≤ k) :
    Relation.holds (Signed.lift w) (Diff.le a b k : Diff Node D) :=
  (assumeLe_sound (top_sound _) (const_sound k) h).1

theorem Diff.eq_holds {w : Term → Int} {a b : Node} {k : Int}
    (h : Signed.val w a - Signed.val w b = k) :
    Relation.holds (Signed.lift w) (Diff.eq a b k : Diff Node D) := by
  show γ (const k) (Signed.val w a - Signed.val w b)
  rw [h]
  exact const_sound k

/-- The facts of `let x = e` hold once `x` has the value of `e`. -/
theorem letFacts_sound {x : Var} {e : Expr} {ρ : Env} {μ μ' : Store} {v : Value}
    (he : Eval ρ μ e (.ok v) μ') {f : Diff Node D} (hf : f ∈ (letFacts x e : List (Diff Node D)))
    (hn : f.noLen = true) : Relation.holds (Signed.lift (Term.val ((x, v) :: ρ))) f := by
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
      have hxv : Signed.val (Term.val ((x, v) :: ρ)) (.var x) = v.num := by
        simp [Signed.val, Signed.var, Term.val, intOf, List.lookup]
      omega
  · cases hf

/-! ## Goals -/

/-- `g` holds when the terms have the values `v`. -/
def Goal.holds (v : Term → Int) (g : Goal) : Prop :=
  match g.bound with
  | .le k => Signed.val v g.a - Signed.val v g.b ≤ k
  | .eq k => Signed.val v g.a - Signed.val v g.b = k
  | .ne k => Signed.val v g.a - Signed.val v g.b ≠ k

/-- `g` is only on names and `0`. -/
def Goal.noLen (g : Goal) : Bool := g.a.noLen && g.b.noLen

theorem Goal.fact_holds {v : Term → Int} {g : Goal} (h : g.holds v) :
    Relation.holds (Signed.lift v) (g.fact : Diff Node D) := by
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

theorem Goal.decides_holds {v : Term → Int} {g : Goal} {f : Diff Node D}
    (h : g.decides f = true) (hf : Relation.holds (Signed.lift v) f) : g.holds v := by
  simp only [Goal.decides, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ha, hb⟩, hk⟩ := h
  change γ f.d (Signed.val v f.a - Signed.val v f.b) at hf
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
theorem condGoalsIn_sound {c : Expr} :
    ∀ {env : List (Var × Option (List Node × Int))} {b : Bool} {ρ₀ ρ : Env} {μ μ' : Store},
      EnvOk ρ₀ ρ env → Eval ρ μ c (.ok (.bool b)) μ' →
      ∀ g ∈ condGoalsIn env c b, g.noLen = true → g.holds (Term.val ρ₀) := by
  induction c with
  | binop op l r =>
    intro env b ρ₀ ρ μ μ' henv he g hg hn
    generalize hres : Outcome.ok (Value.bool b) = res at he
    cases he with
    | binopErrL _ => cases hres
    | binopErrR _ _ => cases hres
    | binop hl hr =>
      unfold condGoalsIn at hg
      split at hg
      · rename_i x y d e hxy
        split at hg <;> simp only [List.mem_singleton, List.not_mem_nil] at hg
        all_goals
          subst hg
          simp only [Goal.noLen, Bool.and_eq_true] at hn
          have hlr := sides_valIn henv hxy (by obtain ⟨_, _⟩ := hn; assumption)
            (by obtain ⟨_, _⟩ := hn; assumption) hl hr
          have hc := cmp_num (by rfl) hres
          simp [BinOp.denote] at hc
          simp only [Goal.holds]
          omega
      · cases hg
  | ite c₁ c₂ c₃ ih₁ ih₂ _ =>
    intro env b ρ₀ ρ μ μ' henv he g hg hn
    unfold condGoalsIn at hg
    split at hg
    · rename_i heq
      cases heq
    · -- `not c₁`: `c₁` gives `!b`
      rename_i heq
      cases heq
      cases he with
      | ifT h1 h2 =>
        cases h2
        exact ih₁ henv h1 g hg hn
      | ifF h1 h2 =>
        cases h2
        exact ih₁ henv h1 g hg hn
    · rename_i heq
      cases heq
      rcases List.mem_append.mp hg with hg | hg
      · cases he with
        | ifT h1 _ => exact ih₁ henv h1 g hg hn
        | ifF _ h2 => cases h2
      · cases he with
        | ifT _ h2 => exact ih₂ henv h2 g hg hn
        | ifF _ h2 => cases h2
    · rename_i heq
      cases heq
    · simp at hg
  | letin y e1 e2 _ ih₂ =>
    -- `c` after `let y = e1`: `y` is the sum of `e1`
    intro env b ρ₀ ρ μ μ' henv he g hg hn
    generalize hres : Outcome.ok (Value.bool b) = res at he
    cases he with
    | letinErr _ => cases hres
    | letin h1 h2 =>
      cases hres
      exact ih₂ (EnvOk.cons henv h1) h2 g hg hn
  | _ => intro env b ρ₀ ρ μ μ' _ he g hg; simp [condGoalsIn] at hg

/-- `condGoalsIn_sound` outside any `let`. -/
theorem condGoals_sound {c : Expr} :
    ∀ {b : Bool} {ρ : Env} {μ μ' : Store}, Eval ρ μ c (.ok (.bool b)) μ' →
      ∀ g ∈ condGoals c b, g.noLen = true → g.holds (Term.val ρ) :=
  fun he => condGoalsIn_sound EnvOk.nil he

/-- The facts of `c` when it is `b` hold when `c` gives `b`. -/
theorem condFacts_sound {c : Expr} {b : Bool} {ρ : Env} {μ μ' : Store}
    (he : Eval ρ μ c (.ok (.bool b)) μ') {f : Diff Node D}
    (hf : f ∈ (condFacts c b : List (Diff Node D))) (hn : f.noLen = true) :
    Relation.holds (Signed.lift (Term.val ρ)) f := by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  have hgn : g.noLen = true := by
    unfold Goal.fact at hn
    split at hn <;> simpa [Diff.noLen, Diff.le, Diff.eq, Goal.noLen] using hn
  exact Goal.fact_holds (condGoals_sound he g hg hgn)

/-- If the goals of `c` (`exactGoals`) hold, `c` is true. -/
theorem exactGoals_sound {c : Expr} :
    ∀ {env : List (Var × Option (List Node × Int))} {gs : List Goal} {ρ₀ ρ : Env} {μ μ' : Store}
      {v : Value}, EnvOk ρ₀ ρ env → exactGoals env c = some gs →
      (∀ g ∈ gs, g.noLen = true) → (∀ g ∈ gs, g.holds (Term.val ρ₀)) →
      Eval ρ μ c (.ok v) μ' → v = .bool true := by
  induction c with
  | binop op l r =>
    intro env gs ρ₀ ρ μ μ' v henv h hn hh he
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
        unfold condGoalsIn
        split
        · rename_i x y d e hxy
          split
          all_goals
            intro hne hn hh
            first
            | exact absurd rfl hne
            | contradiction
            | have hg := hh _ (List.mem_singleton_self _)
              have hgn := hn _ (List.mem_singleton_self _)
              simp only [Goal.noLen, Bool.and_eq_true] at hgn
              have hlr := sides_valIn henv hxy (by obtain ⟨_, _⟩ := hgn; assumption)
                (by obtain ⟨_, _⟩ := hgn; assumption) hl hr
              have hc := cmp_num (by rfl) hres
              simp only [Goal.holds] at hg
              simp [BinOp.denote] at hc
              subst hc
              simp only [Value.bool.injEq, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq]
              omega
        · intro hne
          exact absurd rfl hne
  | ite c₁ c₂ c₃ ih₁ ih₂ _ =>
    intro env gs ρ₀ ρ μ μ' v henv h hn hh he
    unfold exactGoals at h
    split at h
    · rename_i heq
      cases heq
      cases h1 : exactGoals env c₁ <;> cases h2 : exactGoals env c₂ <;> simp [h1, h2] at h
      subst h
      have hn1 := fun g hg => hn g (List.mem_append_left _ hg)
      have hh1 := fun g hg => hh g (List.mem_append_left _ hg)
      cases he with
      | ifT hc ht =>
        exact ih₂ henv h2 (fun g hg => hn g (List.mem_append_right _ hg))
          (fun g hg => hh g (List.mem_append_right _ hg)) ht
      | ifF hc _ => cases ih₁ henv h1 hn1 hh1 hc
    · rename_i heq
      cases heq
    · cases h
  | _ => intro env gs ρ₀ ρ μ μ' v _ h; simp [exactGoals] at h

end AbsInt

end Diva
