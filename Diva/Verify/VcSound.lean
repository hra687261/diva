import Diva.Verify.Vc

/-!
# Soundness of the proof obligations (proved)

`vc_sound`: the formula of `Vc.vc` gives `wp`. `vc_body` applies it to the body of a
function, for `diva prove`.
-/

namespace Diva.Vc

open Formula

/-- `genList` gives `gen` of the list `Expr.ofList es`. -/
theorem genList_eq {locals : List (Var × LocalFn)} {fs : List (Var × Option Callable)}
    {σ : List (Var × SVal)} : ∀ {n : Nat} {st : STerm} {es : List Expr},
      genList locals fs σ n st es = gen locals fs σ n st (Expr.ofList es)
  | _, _, [] => by simp [genList, gen]
  | _, _, a :: as => by simp only [genList, gen, Expr.ofList, genList_eq]

/-- The function that `c` calls. -/
def calleeFn : Callee → Option RecFun
  | .start g => some g
  | .after g .. => some g
  | .val _ => none

/-- The arguments that `c` got so far. -/
def calleeArgs : Callee → List Value
  | .after _ vs .. => vs
  | _ => []

/-- The number of arguments that `c` waits for. -/
def calleeLeft : Callee → Nat
  | .start g => g.rest.length + 1
  | .after _ _ _ _ ps => ps.length + 1
  | .val _ => 0

/-- The names of `σ` have the values that `σ` gives them, in `ρ` and `ρF`. -/
def Agree (σ : List (Var × SVal)) (ρ : Diva.Env) (ρF : Formula.Env) : Prop :=
  ∀ x s, σ.lookup x = some s → ∃ v, ρ.lookup x = some v ∧ s.Is ρF v

/-- Each value of `σ` only reads the first `k` numbered integers. -/
def SBelow (k : Nat) (σ : List (Var × SVal)) : Prop := ∀ p ∈ σ, p.2.Below k


/-- The values `vs` fit the kinds `ks`, one kind for each value. -/
def KindsHold : List SlotKind → List Value → Prop
  | [], [] => True
  | k :: ks, v :: vs => k.Fits v ∧ KindsHold ks vs
  | _, _ => False

/-- The contract `sp` where the values `os` come before the arguments. -/
def _root_.Diva.FunSpec.after (sp : FunSpec) (os : List Value) : FunSpec where
  pre vs μ := sp.pre (os ++ vs) μ
  post vs μ v μ' := sp.post (os ++ vs) μ v μ'

/-- The contract of the function `f` in `ρ`: the predicates `pre f` and `postOf f`. -/
def specOf (ρ : Formula.Env) (f : Var) : FunSpec := ⟨ρ.pre f, ρ.postOf f⟩

/-- The contract of `c`, the function `f`, in `ρ`: the contract of `f` in `ρ`, after the
    arguments `c.outer`. -/
def Callable.contract (c : Callable) (f : Var) (ρ : Formula.Env) : FunSpec :=
  (specOf ρ f).after (c.outer.map (·.denote ρ))

/-- The contract `c` says what the contract `sp` says. A call can use `c`: its precondition
    implies that of `sp`, and the postcondition of `sp` gives that of `c`. -/
def StLink (c sp : FunSpec) : Prop :=
  (∀ vs μ, c.pre vs μ → sp.pre vs μ) ∧
  (∀ vs μ v μ', c.pre vs μ → sp.post vs μ v μ' → c.post vs μ v μ')

/-- `StLink`, and the body of the function can be checked against `c`: the precondition of
    `sp` gives arguments of the kinds `ks` where the precondition of `c` holds, and the
    postcondition of `c` gives that of `sp`. -/
def StBodyLink (ks : List SlotKind) (c sp : FunSpec) : Prop :=
  StLink c sp ∧
  (∀ vs μ, sp.pre vs μ → KindsHold ks vs ∧ c.pre vs μ) ∧
  (∀ vs μ v μ', c.pre vs μ → c.post vs μ v μ' → sp.post vs μ v μ')

/-- The postcondition of `sp` holds only on results of the kind `k`. -/
def _root_.Diva.FunSpec.Gives (sp : FunSpec) : SlotKind → Prop
  | .val => True
  | k => ∀ vs μ v μ', sp.post vs μ v μ' → k.Fits v

theorem _root_.Diva.FunSpec.Gives.fits {sp : FunSpec} {vs : List Value} {μ μ' : Store} {v : Value} :
    ∀ {k : SlotKind}, sp.Gives k → sp.post vs μ v μ' → k.Fits v
  | .int, h, hp | .bool, h, hp | .store, h, hp => h _ _ _ _ hp
  | .val, _, _ => trivial

/-- The contract of `c`, the function `f`, in `ρ` says what the contract `sp` says. -/
def Callable.Link (c : Callable) (f : Var) (ρ : Formula.Env) (sp : FunSpec) : Prop :=
  StLink (c.contract f ρ) sp ∧ sp.Gives c.res

/-- `fs` gives the functions of `Γ` by name, as `wp` finds them: the first function of `Γ`
    with the name. -/
structure FunsOk (ρ : Diva.Env) (ρF : Formula.Env) (Γ : List RecFun)
    (fs : List (Var × Option Callable)) : Prop where
  /-- A name that `fs` doesn't have isn't the name of a function of `Γ`. -/
  absent : ∀ {x}, fs.lookup x = none → Γ.find? (·.name == x) = none
  /-- A function that `fs` says can be called has its number of parameters and its closure
      in `ρ`, and its contract is the predicates of its name in `ρF`. -/
  found : ∀ {x c}, fs.lookup x = some (some c) → ∃ g, Γ.find? (·.name == x) = some g ∧
    c.arity = g.rest.length + 1 ∧ ρ.lookup x = some g.clos ∧
    (∀ t ∈ c.outer, t.Below ρF.tmps.length) ∧ c.Link x ρF g.spec

/-- `c` is the value or the function that `s` stands for in `ρ`. A function comes with the
    link of its contract to its predicates. -/
def SVal.Of (Γ : List RecFun) (ρ : Formula.Env) (s : SVal) (c : Callee) : Prop :=
  match s with
  | .fn x f ts k => ∃ g, Γ.find? (·.name == x) = some g ∧ calleeFn c = some g ∧
      calleeLeft c = k ∧ calleeArgs c = ts.map (·.denote ρ) ∧
      (∀ t ∈ f.outer, t.Below ρ.tmps.length) ∧ f.Link x ρ g.spec
  | _ => ∃ v, c = .val v ∧ s.Is ρ v

/-- The names `ys` hold the values `os` in `ρ`. -/
def Lookups (ρ : Diva.Env) : List Var → List Value → Prop
  | [], [] => True
  | y :: ys, o :: os => ρ.lookup y = some o ∧ Lookups ρ ys os
  | _, _ => False

/-- `Lookups` gives one value for each name. -/
theorem Lookups.length {ρ : Diva.Env} : ∀ {ys : List Var} {os : List Value}, Lookups ρ ys os →
    os.length = ys.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => by simp [Lookups.length h]

/-- Each function `f` of `locals`, `l`, has a contract in `S`. Where the names `l.outer` hold
    the values `os`, its contract is the contract of `f` in `ρF`, after `os`. -/
def LocalsOk (S : Contracts) (locals : List (Var × LocalFn)) (ρF : Formula.Env) :
    Prop :=
  ∀ f l, locals.lookup f = some l → ∃ c, S f = some c ∧
    ∀ E os, Lookups E l.outer os →
      StBodyLink l.kinds ((specOf ρF f).after os) (c E) ∧
      (c E).Gives l.res


/-! ### Numbered integers added at the end -/

theorem pushAll_nil (ρ : Formula.Env) : ρ.pushAll [] = ρ := by
  simp [Formula.Env.pushAll]

theorem pushAll_append (ρ : Formula.Env) (a b : List Slot) :
    (ρ.pushAll a).pushAll b = ρ.pushAll (a ++ b) := by
  simp [Formula.Env.pushAll, List.append_assoc]

theorem push_pushAll (ρ : Formula.Env) (n : Int) (ns : List Slot) :
    (ρ.push n).pushAll ns = ρ.pushAll (.int n :: ns) := by
  simp [Formula.Env.push, pushAll_append]

theorem pushV_pushAll (ρ : Formula.Env) (v : Value) (ns : List Slot) :
    (ρ.pushV v).pushAll ns = ρ.pushAll (v :: ns) := by
  simp [Formula.Env.pushV, pushAll_append]

theorem pushS_pushAll (ρ : Formula.Env) (μ : Store) (ns : List Slot) :
    (ρ.pushS μ).pushAll ns = ρ.pushAll (.store μ :: ns) := by
  simp [Formula.Env.pushS, pushAll_append]

theorem length_pushV (ρ : Formula.Env) (v : Value) :
    (ρ.pushV v).tmps.length = ρ.tmps.length + 1 := by
  simp [Formula.Env.pushV, Formula.Env.pushAll]

theorem length_pushS (ρ : Formula.Env) (μ : Store) :
    (ρ.pushS μ).tmps.length = ρ.tmps.length + 1 := by
  simp [Formula.Env.pushS, Formula.Env.pushAll]

theorem length_pushAll (ρ : Formula.Env) (ns : List Slot) :
    (ρ.pushAll ns).tmps.length = ρ.tmps.length + ns.length := by
  simp [Formula.Env.pushAll]

theorem length_push (ρ : Formula.Env) (n : Int) :
    (ρ.push n).tmps.length = ρ.tmps.length + 1 := by
  simp [Formula.Env.push, length_pushAll]

theorem SVal.Below.mono {k l : Nat} (hkl : k ≤ l) : ∀ {s : SVal}, s.Below k → s.Below l
  | .int _, h => Term.Below.mono hkl h
  | .bool _, h => Formula.Below.mono hkl h
  | .unit, _ => trivial
  | .val _, h => VTerm.Below.mono hkl h
  | .fn .., h => fun t ht => (h t ht).mono hkl
  | .never, _ => trivial

/-- The value terms `ts` keep their values when numbered values come after. -/
theorem map_vdenote_pushAll {ρ : Formula.Env} (ns : List Slot) {ts : List VTerm}
    (h : ∀ t ∈ ts, t.Below ρ.tmps.length) :
    ts.map (·.denote (ρ.pushAll ns)) = ts.map (·.denote ρ) :=
  List.map_congr_left fun t ht => VTerm.denote_pushAll ρ ns (h t ht)

theorem SVal.is_pushAll {ρ : Formula.Env} (ns : List Slot) {v : Value} :
    ∀ {s : SVal}, s.Below ρ.tmps.length → (s.Is (ρ.pushAll ns) v ↔ s.Is ρ v)
  | .int _, h => by simp only [SVal.Is, Term.denote_pushAll ρ ns h]
  | .bool _, h => by simp only [SVal.Is, Formula.denote_pushAll ns ρ h]
  | .unit, _ => Iff.rfl
  | .val _, h => by simp only [SVal.Is, VTerm.denote_pushAll ρ ns h]
  | .fn .., _ => Iff.rfl
  | .never, _ => Iff.rfl

/-- A value that `lookup` finds is in the list. -/
theorem lookup_mem : ∀ {σ : List (Var × SVal)} {x : Var} {s : SVal},
    σ.lookup x = some s → ∃ y, (y, s) ∈ σ
  | [], _, _, h => by simp at h
  | (y, t) :: σ, x, s, h => by
    simp only [List.lookup] at h
    split at h
    · cases h
      exact ⟨y, List.mem_cons_self ..⟩
    · obtain ⟨z, hz⟩ := lookup_mem h
      exact ⟨z, List.mem_cons_of_mem _ hz⟩

theorem Agree.pushAll {σ : List (Var × SVal)} {ρ : Diva.Env} {ρF : Formula.Env}
    (h : Agree σ ρ ρF) (hσ : SBelow ρF.tmps.length σ) (ns : List Slot) :
    Agree σ ρ (ρF.pushAll ns) := by
  intro x s hs
  obtain ⟨v, hv, his⟩ := h x s hs
  obtain ⟨y, hy⟩ := lookup_mem hs
  exact ⟨v, hv, (SVal.is_pushAll ns (hσ _ hy)).mpr his⟩

/-- The contract of `c` keeps its meaning when numbered integers come after. -/
theorem Callable.contract_pushAll {c : Callable} {f : Var} {ρ : Formula.Env} (ns : List Slot)
    (h : ∀ t ∈ c.outer, t.Below ρ.tmps.length) :
    c.contract f (ρ.pushAll ns) = c.contract f ρ := by
  simp only [Callable.contract, map_vdenote_pushAll ns h]
  rfl

theorem Callable.link_pushAll {c : Callable} {f : Var} {ρ : Formula.Env} (ns : List Slot)
    {sp : FunSpec} (h : ∀ t ∈ c.outer, t.Below ρ.tmps.length) :
    c.Link f (ρ.pushAll ns) sp = c.Link f ρ sp := by
  simp only [Callable.Link, Callable.contract_pushAll ns h]

/-- `LocalsOk` reads only the predicates, which `pushAll` keeps. -/
theorem LocalsOk.pushAll {S : Contracts} {locals : List (Var × LocalFn)}
    {ρ : Formula.Env} (h : LocalsOk S locals ρ) (ns : List Slot) :
    LocalsOk S locals (ρ.pushAll ns) := h

/-- `FunsOk` stays true when numbered integers come after. -/
theorem FunsOk.pushAll {ρ : Diva.Env} {ρF : Formula.Env} {Γ : List RecFun}
    {fs : List (Var × Option Callable)} (h : FunsOk ρ ρF Γ fs) (ns : List Slot) :
    FunsOk ρ (ρF.pushAll ns) Γ fs where
  absent := h.absent
  found hx := by
    obtain ⟨g, hg, hk, hl, hb, hc⟩ := h.found hx
    refine ⟨g, hg, hk, hl, ?_, ?_⟩
    · intro t ht
      rw [length_pushAll]
      exact (hb t ht).mono (Nat.le_add_right _ _)
    · rw [Callable.link_pushAll ns hb]
      exact hc

theorem SBelow.mono {k l : Nat} (hkl : k ≤ l) {σ : List (Var × SVal)} (h : SBelow k σ) :
    SBelow l σ :=
  fun p hp => (h p hp).mono hkl

/-- A name and its value, in front of `σ`, `ρ`. -/
theorem Agree.cons {σ : List (Var × SVal)} {ρ : Diva.Env} {ρF : Formula.Env} {x : Var}
    {s : SVal} {v : Value} (h : Agree σ ρ ρF) (hx : s.Is ρF v) :
    Agree ((x, s) :: σ) ((x, v) :: ρ) ρF := by
  intro y t ht
  by_cases hyx : (y == x) = true
  · simp only [List.lookup, hyx, Option.some.injEq] at ht ⊢
    subst ht
    exact ⟨v, rfl, hx⟩
  · simp only [List.lookup, hyx] at ht ⊢
    exact h y t ht

theorem SBelow.cons {k : Nat} {σ : List (Var × SVal)} {x : Var} {s : SVal}
    (hs : s.Below k) (h : SBelow k σ) : SBelow k ((x, s) :: σ) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hs
  · exact h p hp

/-! ### Values and functions -/

/-- A value that isn't a function stands for `.val v`. -/
theorem SVal.of_val {Γ : List RecFun} {ρ : Formula.Env} {v : Value} :
    ∀ {s : SVal}, s.Is ρ v → s.Of Γ ρ (.val v)
  | .int _, h | .bool _, h | .unit, h | .val _, h => ⟨v, rfl, h⟩
  | .fn .., h => h.elim
  | .never, h => h.elim

/-- What a value that isn't a function stands for. -/
theorem SVal.of_not_fn {Γ : List RecFun} {ρ : Formula.Env} {c : Callee} {s : SVal}
    (h : s.Of Γ ρ c) (hs : ∀ i c ts k, s ≠ .fn i c ts k) : ∃ v, c = .val v ∧ s.Is ρ v := by
  cases s with
  | fn i c ts k => exact (hs i c ts k rfl).elim
  | int _ | bool _ | unit | val _ | never => exact h

theorem binVal_not_fn {op : BinOp} {a b : SVal} {x : Formula × SVal}
    (h : binVal op a b = some x) : (∀ i c ts k, a ≠ .fn i c ts k) ∧ ∀ i c ts k, b ≠ .fn i c ts k := by
  constructor
  · rintro i c ts k rfl
    cases op <;> cases b <;> simp [binVal] at h
  · rintro i c ts k rfl
    cases op <;> cases a <;> simp [binVal] at h

theorem joinVal_not_fn {m : Nat} {p : Formula} {a b : SVal} {x : List Step × SVal}
    (h : joinVal m p a b = some x) : (∀ i c ts k, a ≠ .fn i c ts k) ∧ ∀ i c ts k, b ≠ .fn i c ts k := by
  constructor
  · rintro i c ts k rfl
    cases b <;> simp [joinVal, SVal.isFn] at h
  · rintro i c ts k rfl
    cases a <;> simp [joinVal, SVal.isFn] at h

theorem nameVal_not_fn {m : Nat} {s : SVal} {x : List Step × SVal}
    (h : nameVal m s = some x) : ∀ i c ts k, s ≠ .fn i c ts k := by
  rintro i c ts k rfl
  simp [nameVal] at h

/-! ### The functions of `Γ` -/

/-- A name that isn't in `fs`, in front of `ρ`, leaves the functions of `Γ` as they are. -/
theorem FunsOk.cons {ρ : Diva.Env} {ρF : Formula.Env} {x : Var} {v : Value} {Γ : List RecFun}
    {fs : List (Var × Option Callable)} (h : FunsOk ρ ρF Γ fs) (hx : fs.lookup x = none) :
    FunsOk ((x, v) :: ρ) ρF Γ fs where
  absent := h.absent
  found {y c} hy := by
    obtain ⟨g, hg, hk, hl, hb, hc⟩ := h.found hy
    have hyx : (y == x) = false := by
      rw [beq_eq_false_iff_ne]
      rintro rfl
      rw [hx] at hy
      cases hy
    exact ⟨g, hg, hk, by simp only [List.lookup, hyx]; exact hl, hb, hc⟩

/-- The function `G`, named `f`, in front of `Γ`, with what a call of `f` needs: `c`. -/
theorem FunsOk.cons_fun {ρ : Diva.Env} {ρF : Formula.Env} {Γ : List RecFun}
    {fs : List (Var × Option Callable)} {f : Var} {c : Callable} {G : RecFun}
    (h : FunsOk ρ ρF Γ fs) (hf : fs.lookup f = none) (hG : G.name = f)
    (hk : c.arity = G.rest.length + 1) (hb : ∀ t ∈ c.outer, t.Below ρF.tmps.length)
    (hc : c.Link f ρF G.spec) :
    FunsOk ((f, G.clos) :: ρ) ρF (G :: Γ) ((f, some c) :: fs) where
  absent {x} hx := by
    simp only [List.lookup] at hx
    split at hx
    case h_1 => cases hx
    case h_2 hxf =>
      have hGx : (G.name == x) = false := by
        rw [hG, beq_eq_false_iff_ne]
        intro hfx
        rw [hfx, beq_self_eq_true] at hxf
        cases hxf
      simp [List.find?, hGx, h.absent hx]
  found {x c'} hx := by
    simp only [List.lookup] at hx
    split at hx
    case h_1 hxf =>
      cases hx
      have hfx : x = f := beq_iff_eq.mp hxf
      subst hfx
      exact ⟨G, by simp [List.find?, hG], hk, by simp [List.lookup], hb, hc⟩
    case h_2 hxf =>
      have hGx : (G.name == x) = false := by
        rw [hG, beq_eq_false_iff_ne]
        intro hfx
        rw [hfx, beq_self_eq_true] at hxf
        cases hxf
      obtain ⟨g, hg, hk', hl, hb', hc'⟩ := (h.cons hf (v := G.clos)).found hx
      exact ⟨g, by simp [List.find?, hGx, hg], hk', hl, hb', hc'⟩

/-! ### Calls -/

/-- A call on `va` that leaves more parameters: `K` holds for the function after `va`. -/
theorem step_next {g : RecFun} {c : Callee} {k : Nat} {va : Value} {K : CPost} {μ : Store}
    (hf : calleeFn c = some g) (hl : calleeLeft c = k + 2)
    (h : ∀ c', calleeFn c' = some g → calleeLeft c' = k + 1 →
      calleeArgs c' = calleeArgs c ++ [va] → K c' μ) : c.step va K μ := by
  cases c with
  | start g' =>
    simp only [calleeFn, Option.some.injEq] at hf
    subst hf
    simp only [calleeLeft] at hl
    obtain ⟨p, ps, hps⟩ : ∃ p ps, g'.rest = p :: ps := by
      cases hr : g'.rest with
      | nil => simp [hr] at hl
      | cons p ps => exact ⟨p, ps, rfl⟩
    simp only [Callee.step, hps, RecFun.stepResult]
    exact h _ rfl (by simp [calleeLeft, hps] at hl ⊢; omega) rfl
  | after g' vs E p ps =>
    simp only [calleeFn, Option.some.injEq] at hf
    subst hf
    simp only [calleeLeft] at hl
    cases ps with
    | nil => simp at hl
    | cons p' ps' =>
      simp only [Callee.step, RecFun.stepResult]
      exact h _ rfl (by simp [calleeLeft] at hl ⊢; omega) rfl
  | val _ => simp [calleeFn] at hf

/-- A call on `va`, the last argument: the precondition holds, and the postcondition
    gives `K`. -/
theorem step_last {g : RecFun} {c : Callee} {va : Value} {K : CPost} {μ : Store}
    (hf : calleeFn c = some g) (hl : calleeLeft c = 1)
    (hpre : g.spec.pre (calleeArgs c ++ [va]) μ)
    (hpost : ∀ v μ', g.spec.post (calleeArgs c ++ [va]) μ v μ' → K (.val v) μ') :
    c.step va K μ := by
  cases c with
  | start g' =>
    simp only [calleeFn, Option.some.injEq] at hf
    subst hf
    simp only [calleeLeft, Nat.add_eq_right, List.length_eq_zero_iff] at hl
    simp only [Callee.step, hl, RecFun.stepResult]
    exact ⟨hpre, hpost⟩
  | after g' vs E p ps =>
    simp only [calleeFn, Option.some.injEq] at hf
    subst hf
    simp only [calleeLeft, Nat.add_eq_right, List.length_eq_zero_iff] at hl
    subst hl
    simp only [Callee.step, RecFun.stepResult]
    exact ⟨hpre, hpost⟩
  | val _ => simp [calleeFn] at hf

/-! ### Steps -/

theorem wrap_append (a b : List Step) (p : Formula) : wrap (a ++ b) p = wrap a (wrap b p) := by
  induction a with
  | nil => rfl
  | cons s a ih => cases s <;> simp [wrap, ih]

theorem tmps_append (a b : List Step) : tmps (a ++ b) = tmps a + tmps b := by
  induction a with
  | nil => simp [tmps]
  | cons s a ih => cases s <;> simp [tmps, ih] <;> omega

theorem tmps_guard (q : Formula) (s : List Step) : tmps (s.map (guard q)) = tmps s := by
  induction s with
  | nil => rfl
  | cons s ss ih => cases s <;> simp [tmps, guard, ih]


/-- The steps of the branch taken: `q` holds, so each guarded step is the step. -/
theorem wrap_guard_true {q p : Formula} :
    ∀ {s : List Step} {ρ : Formula.Env}, q.Below ρ.tmps.length → q.denote ρ →
      (wrap (s.map (guard q)) p).denote ρ → (wrap s p).denote ρ
  | [], _, _, _, h => h
  | .hyp k _ :: s, ρ, hb, hq, h => fun x hx => by
    have hq' : q.denote (ρ.pushAll [k.slot x]) := (Formula.denote_pushAll _ ρ hb).mpr hq
    exact wrap_guard_true (by rw [length_pushAll]; exact hb.mono (Nat.le_add_right _ _)) hq'
      (h x fun _ => hx)
  | .check _ :: s, ρ, hb, hq, ⟨hc, h⟩ => ⟨hc hq, wrap_guard_true hb hq h⟩

/-- The steps of the branch not taken: `q` doesn't hold, so each guarded step holds. -/
theorem wrap_guard_false {q p : Formula} :
    ∀ {s : List Step} {ρ : Formula.Env}, q.Below ρ.tmps.length → ¬ q.denote ρ →
      (wrap (s.map (guard q)) p).denote ρ →
      ∃ ns, ns.length = tmps s ∧ p.denote (ρ.pushAll ns)
  | [], ρ, _, _, h => ⟨[], rfl, by rw [pushAll_nil]; exact h⟩
  | .hyp k _ :: s, ρ, hb, hq, h => by
    have hq' : ¬ q.denote (ρ.pushAll [k.slot k.default]) := fun h' =>
      hq ((Formula.denote_pushAll _ ρ hb).mp h')
    obtain ⟨ns, hns, hp⟩ := wrap_guard_false
      (by rw [length_pushAll]; exact hb.mono (Nat.le_add_right _ _))
      hq' (h k.default fun h' => (hq' h').elim)
    rw [pushAll_append] at hp
    exact ⟨k.slot k.default :: ns, by simp [tmps, hns], hp⟩
  | .check _ :: s, ρ, hb, hq, ⟨_, h⟩ => by
    obtain ⟨ns, hns, hp⟩ := wrap_guard_false (s := s) hb hq h
    exact ⟨ns, by simp [tmps, hns], hp⟩


/-- The value of `assert p` reads no numbered entry. -/
theorem assertVal_below (k : Nat) (p : Formula) : (assertVal p).Below k := by
  unfold assertVal
  split
  case h_1 => trivial
  case h_2 => trivial

/-- Where `p` holds, the value of `assert p` is `()`. -/
theorem assertVal_is {ρ : Formula.Env} {p : Formula} (h : p.denote ρ) :
    (assertVal p).Is ρ .unit := by
  unfold assertVal
  split
  case h_1 => exact h.elim
  case h_2 => rfl

/-! ### The facts of `nameVal`, `joinVal` and `binVal` -/

theorem tmp_push (ρ : Formula.Env) (n : Int) :
    (Term.tmp ρ.tmps.length).denote (ρ.push n) = n := by
  simp [Term.denote, Formula.Env.push, Formula.Env.pushAll, toInt]

/-- `tmp_push`, with `push` unfolded. -/
theorem tmp_pushAll (ρ : Formula.Env) (n : Int) :
    (Term.tmp ρ.tmps.length).denote (ρ.pushAll [.int n]) = n :=
  tmp_push ρ n

/-- The boolean of the numbered entry `m`, after `ρ`'s entries. -/
theorem btmp_pushAll (ρ : Formula.Env) (b : Bool) :
    (BTerm.tmp ρ.tmps.length).denote (ρ.pushAll [.val (.bool b)]) = b := by
  simp [BTerm.denote, Formula.Env.pushAll, Formula.toBool]

theorem nameVal_ok {m : Nat} {s : SVal} {hx : List Step} {sx : SVal}
    (h : nameVal m s = some (hx, sx)) (hs : s.Below m) : sx.Below (m + tmps hx) := by
  cases s with
  | int t =>
    simp only [nameVal, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [SVal.Below, Term.Below, tmps]
  | bool p =>
    simp only [nameVal, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [SVal.Below, isTrue, Formula.Below, BTerm.Below, tmps]
  | unit =>
    simp only [nameVal, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    trivial
  | val _ =>
    simp only [nameVal, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa [tmps] using hs
  | fn | never => simp [nameVal] at h

/-- After the steps of `nameVal`, its value is the value of `s`. -/
theorem nameVal_sound {ρ : Formula.Env} {s : SVal} {v : Value} {hx : List Step} {sx : SVal}
    {P : Formula} (h : nameVal ρ.tmps.length s = some (hx, sx))
    (hs : s.Below ρ.tmps.length) (hv : s.Is ρ v) (hw : (wrap hx P).denote ρ) :
    ∃ ns : List Slot, ns.length = tmps hx ∧ P.denote (ρ.pushAll ns) ∧
      sx.Is (ρ.pushAll ns) v := by
  cases s with
  | int t =>
    simp only [nameVal, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have ht : t.denote (ρ.pushAll [.int (t.denote ρ)]) = t.denote ρ :=
      Term.denote_pushAll ρ _ hs
    have hP := hw (t.denote ρ) (by
      show (Term.tmp ρ.tmps.length).denote (ρ.pushAll [.int (t.denote ρ)]) =
        t.denote (ρ.pushAll [.int (t.denote ρ)])
      rw [tmp_pushAll, ht])
    refine ⟨[.int (t.denote ρ)], rfl, hP, ?_⟩
    show v = .int ((Term.tmp ρ.tmps.length).denote (ρ.pushAll [.int (t.denote ρ)]))
    rw [tmp_pushAll]
    exact hv
  | bool p =>
    simp only [nameVal, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨b, rfl, hb⟩ := hv
    have hp : p.denote (ρ.pushAll [.val (.bool b)]) ↔ p.denote ρ :=
      Formula.denote_pushAll _ ρ hs
    have hP := hw b (by
      show (BTerm.tmp ρ.tmps.length).denote (ρ.pushAll [.val (.bool b)]) = true ↔
        p.denote (ρ.pushAll [.val (.bool b)])
      rw [btmp_pushAll, hp]
      exact hb)
    refine ⟨[.val (.bool b)], rfl, hP, b, rfl, ?_⟩
    show b = true ↔ (BTerm.tmp ρ.tmps.length).denote (ρ.pushAll [.val (.bool b)]) = true
    rw [btmp_pushAll]
  | unit =>
    simp only [nameVal, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, by rw [pushAll_nil]; exact hw, by rw [pushAll_nil]; exact hv⟩
  | val _ =>
    simp only [nameVal, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, by rw [pushAll_nil]; exact hw, by rw [pushAll_nil]; exact hv⟩
  | fn | never => exact hv.elim

/-- No step: the value is read in `ρ` itself. -/
theorem no_steps {ρ : Formula.Env} {P : Formula} {s : SVal} {v : Value}
    (hw : (wrap [] P).denote ρ) (hs : s.Is ρ v) :
    ∃ ns : List Slot, ns.length = tmps [] ∧ P.denote (ρ.pushAll ns) ∧
      s.Is (ρ.pushAll ns) v :=
  ⟨[], rfl, by rw [pushAll_nil]; exact hw, by rw [pushAll_nil]; exact hs⟩

/-- `joinVal` when the first branch raises: the value of the second branch. -/
theorem joinVal_never_left {m : Nat} {p : Formula} {b : SVal} {hv : List Step} {v : SVal}
    (h : joinVal m p .never b = some (hv, v)) : hv = [] ∧ v = b := by
  cases b <;> simp [joinVal, SVal.isFn] at h <;> exact ⟨h.1, h.2.symm⟩

/-- `joinVal` when the second branch raises: the value of the first branch. -/
theorem joinVal_never_right {m : Nat} {p : Formula} {a : SVal} {hv : List Step} {v : SVal}
    (h : joinVal m p a .never = some (hv, v)) : hv = [] ∧ v = a := by
  cases a <;> simp [joinVal, SVal.isFn] at h <;> exact ⟨h.1, h.2.symm⟩

theorem joinVal_ok {m : Nat} {p : Formula} {a b : SVal} {hv : List Step} {v : SVal}
    (h : joinVal m p a b = some (hv, v)) (hp : p.Below m) (ha : a.Below m) (hb : b.Below m) :
    v.Below (m + tmps hv) := by
  -- a branch that raises: the value of the other branch
  by_cases hna : a = .never
  · subst hna
    obtain ⟨rfl, rfl⟩ := joinVal_never_left h
    exact hb
  by_cases hnb : b = .never
  · subst hnb
    obtain ⟨rfl, rfl⟩ := joinVal_never_right h
    exact ha
  cases a with
  | int a =>
    cases b with
    | int b =>
      simp only [joinVal, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      show m < m + (0 + 1)
      omega
    | bool _ | unit | val _ | fn => simp [joinVal] at h
    | never => exact absurd rfl hnb
  | bool a =>
    cases b with
    | bool b =>
      simp only [joinVal, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨hp, ha⟩, ⟨hp, hb⟩⟩
    | int _ | unit | val _ | fn => simp [joinVal] at h
    | never => exact absurd rfl hnb
  | unit =>
    cases b with
    | unit =>
      simp only [joinVal, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      trivial
    | int _ | bool _ | val _ | fn => simp [joinVal] at h
    | never => exact absurd rfl hnb
  | val _ | fn => cases b <;> simp [joinVal, SVal.isFn] at h <;> exact absurd rfl hnb
  | never => exact absurd rfl hna

/-- After the steps of `joinVal`, its value is the value of the branch that runs. -/
theorem joinVal_sound {ρ : Formula.Env} {p P : Formula} {a b s : SVal} {hv : List Step}
    {v : Value} (h : joinVal ρ.tmps.length p a b = some (hv, s))
    (hp : p.Below ρ.tmps.length) (ha : a.Below ρ.tmps.length) (hb : b.Below ρ.tmps.length)
    (hab : p.denote ρ ∧ a.Is ρ v ∨ ¬ p.denote ρ ∧ b.Is ρ v) (hw : (wrap hv P).denote ρ) :
    ∃ ns, ns.length = tmps hv ∧ P.denote (ρ.pushAll ns) ∧ s.Is (ρ.pushAll ns) v := by
  -- a branch that raises: the value of the other branch, and no entry is named
  by_cases hna : a = .never
  · subst hna
    obtain ⟨rfl, rfl⟩ := joinVal_never_left h
    cases hab with
    | inl h => exact h.2.elim
    | inr h => exact no_steps hw h.2
  by_cases hnb : b = .never
  · subst hnb
    obtain ⟨rfl, rfl⟩ := joinVal_never_right h
    cases hab with
    | inl h => exact no_steps hw h.2
    | inr h => exact h.2.elim
  cases a with
  | int a =>
    cases b with
    | int b =>
      simp only [joinVal, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      -- the integer of the branch that runs
      obtain ⟨n, rfl, h1, h2⟩ : ∃ n, v = .int n ∧ (p.denote ρ → n = a.denote ρ) ∧
          (¬ p.denote ρ → n = b.denote ρ) := by
        cases hab with
        | inl h => exact ⟨a.denote ρ, h.2, fun _ => rfl, fun hn => absurd h.1 hn⟩
        | inr h => exact ⟨b.denote ρ, h.2, fun hy => absurd hy h.1, fun _ => rfl⟩
      have hpn : p.denote (ρ.pushAll [.int n]) ↔ p.denote ρ := Formula.denote_pushAll _ ρ hp
      have han : a.denote (ρ.pushAll [.int n]) = a.denote ρ := Term.denote_pushAll ρ _ ha
      have hbn : b.denote (ρ.pushAll [.int n]) = b.denote ρ := Term.denote_pushAll ρ _ hb
      have hP := hw n (by
        show (p.denote (ρ.pushAll [.int n]) → (Term.tmp ρ.tmps.length).denote
              (ρ.pushAll [.int n]) = a.denote (ρ.pushAll [.int n])) ∧
          (¬ p.denote (ρ.pushAll [.int n]) → (Term.tmp ρ.tmps.length).denote
              (ρ.pushAll [.int n]) = b.denote (ρ.pushAll [.int n]))
        rw [hpn, han, hbn, tmp_pushAll]
        exact ⟨h1, h2⟩)
      refine ⟨[.int n], rfl, hP, ?_⟩
      show Value.int n = .int ((Term.tmp ρ.tmps.length).denote (ρ.pushAll [.int n]))
      rw [tmp_pushAll]
    | bool _ | unit | val _ | fn => simp [joinVal] at h
    | never => exact absurd rfl hnb
  | bool a =>
    cases b with
    | bool b =>
      simp only [joinVal, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases hab with
      | inl h =>
        obtain ⟨x, hx, hxa⟩ := h.2
        refine no_steps hw ⟨x, hx, ?_⟩
        simp only [Formula.denote, h.1, true_and, not_true_eq_false, false_and, or_false]
        exact hxa
      | inr h =>
        obtain ⟨x, hx, hxb⟩ := h.2
        refine no_steps hw ⟨x, hx, ?_⟩
        simp only [Formula.denote, h.1, false_and, not_false_eq_true, true_and, false_or]
        exact hxb
    | int _ | unit | val _ | fn => simp [joinVal] at h
    | never => exact absurd rfl hnb
  | unit =>
    cases b with
    | unit =>
      simp only [joinVal, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases hab with
      | inl h => exact no_steps hw h.2
      | inr h => exact no_steps hw h.2
    | int _ | bool _ | val _ | fn => simp [joinVal] at h
    | never => exact absurd rfl hnb
  | val _ | fn => cases b <;> simp [joinVal, SVal.isFn] at h <;> exact absurd rfl hnb
  | never => exact absurd rfl hna

/-- The integer of one fact. -/
theorem binVal_ok {k : Nat} {op : BinOp} {a b : SVal} {c : Formula} {v : SVal}
    (h : binVal op a b = some (c, v)) (ha : a.Below k) (hb : b.Below k) :
    c.Below k ∧ v.Below k := by
  cases a <;> cases b <;> cases op <;>
    simp only [binVal, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> simp_all [SVal.Below, Formula.Below, Term.Below]

theorem binVal_sound {ρ : Formula.Env} {op : BinOp} {a b : SVal} {c : Formula} {s : SVal}
    {va vb : Value} (h : binVal op a b = some (c, s)) (ha : a.Is ρ va) (hb : b.Is ρ vb)
    (hc : c.denote ρ) : ∃ v, op.denote va vb = .ok v ∧ s.Is ρ v := by
  cases a with
  | int a =>
    cases b with
    | int b =>
      simp only [SVal.Is] at ha hb
      subst ha hb
      cases op <;> simp only [binVal, Option.some.injEq, Prod.mk.injEq] at h <;>
        obtain ⟨rfl, rfl⟩ := h <;> simp_all [SVal.Is, Formula.denote, Term.denote, BinOp.denote]
      all_goals omega
    | bool _ | unit | val _ | fn | never => cases op <;> simp [binVal] at h
  | bool a =>
    cases b with
    | bool b =>
      obtain ⟨x, rfl, hx⟩ := ha
      obtain ⟨y, rfl, hy⟩ := hb
      cases op <;> simp only [binVal, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
      case eq =>
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨_, rfl, x == y, rfl, ?_⟩
        simp only [Formula.denote, ← hx, ← hy]
        cases x <;> cases y <;> decide
      case ne =>
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨_, rfl, x != y, rfl, ?_⟩
        simp only [Formula.denote, ← hx, ← hy]
        cases x <;> cases y <;> decide
    | int _ | unit | val _ | fn | never => cases op <;> simp [binVal] at h
  | unit =>
    cases b with
    | unit =>
      simp only [SVal.Is] at ha hb
      subst ha hb
      cases op <;> simp only [binVal, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
        obtain ⟨rfl, rfl⟩ := h <;> simp_all [SVal.Is, Formula.denote, BinOp.denote]
    | int _ | bool _ | val _ | fn | never => cases op <;> simp [binVal] at h
  | val _ => cases op <;> cases b <;> simp [binVal] at h
  | fn | never => exact ha.elim

/-! ### Lists -/

theorem listCond_ok {k : Nat} {v : VTerm} {c : Formula} (h : listCond v = some c)
    (hv : v.Below k) : c.Below k := by
  cases v <;> simp only [listCond, reduceCtorEq, Option.some.injEq] at h <;> subst h
  all_goals first | trivial | exact hv

theorem listCond_sound {ρ : Formula.Env} {v : VTerm} {c : Formula} (h : listCond v = some c)
    (hc : c.denote ρ) : (v.denote ρ).isList = true := by
  have proper : ∀ w : Value, w.isProperList = true → w.isList = true := by
    intro w hw
    cases w <;> simp_all [Value.isProperList, Value.isList]
  cases v <;> simp only [listCond, reduceCtorEq, Option.some.injEq] at h <;> subst h
  case var x => exact proper _ hc
  case tmp i => exact proper _ hc
  case nil => rfl
  case cons a b => rfl

theorem boolArg_below {p : Formula} {t : BTerm} {k : Nat} (h : boolArg p = some t)
    (hp : p.Below k) : t.Below k := by
  unfold boolArg at h
  split at h <;> simp only [reduceCtorEq, Option.some.injEq] at h <;> subst h
  · trivial
  · trivial
  · exact hp

theorem boolArg_is {p : Formula} {t : BTerm} {ρ : Formula.Env} {b : Bool} (h : boolArg p = some t)
    (hb : b = true ↔ p.denote ρ) : b = t.denote ρ := by
  unfold boolArg at h
  split at h
  all_goals simp only [reduceCtorEq, Option.some.injEq] at h
  all_goals subst h
  all_goals cases b <;> simp_all [Formula.denote, BTerm.denote]

theorem asArg_below {s : SVal} {t : VTerm} {k : Nat} (h : s.asArg = some t) (hs : s.Below k) :
    t.Below k := by
  cases s with
  | bool p =>
    simp only [SVal.asArg, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, rfl⟩ := h
    exact boolArg_below hu hs
  | int _ | val _ | unit =>
    simp only [SVal.asArg, Option.some.injEq] at h
    subst h
    exact hs
  | fn _ _ _ _ | never => simp [SVal.asArg] at h

theorem asArg_is {s : SVal} {t : VTerm} {ρ : Formula.Env} {v : Value} (h : s.asArg = some t)
    (hs : s.Is ρ v) : v = t.denote ρ := by
  cases s with
  | bool p =>
    simp only [SVal.asArg, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, rfl⟩ := h
    obtain ⟨b, rfl, hb⟩ := hs
    simp only [VTerm.denote, Value.bool.injEq]
    exact boolArg_is hu hb
  | int _ | val _ | unit =>
    simp only [SVal.asArg, Option.some.injEq] at h
    subst h
    exact hs
  | fn _ _ _ _ | never => simp [SVal.asArg] at h

theorem asArg_not_fn {s : SVal} {t : VTerm} (h : s.asArg = some t) :
    ∀ i c ts k, s ≠ .fn i c ts k := by
  rintro i c ts k rfl
  simp [SVal.asArg] at h

/-- A result that `stResPost` accepts isn't a function. -/
theorem stResPost_not_fn {ρ : Formula.Env} {f : Var} {s s' : STerm} {ts : List VTerm}
    {sv : SVal} (h : (stResPost f s ts s' sv).denote ρ) :
    ∀ i c us k, sv ≠ .fn i c us k := by
  rintro i c us k rfl
  simp [stResPost, SVal.asArg, Formula.denote] at h

/-- `stResPost` on the result `sv`, whose value is `v`, gives the postcondition of `f` on
    `v`. -/
theorem stResPost_sound {ρ : Formula.Env} {f : Var} {s s' : STerm} {ts : List VTerm}
    {sv : SVal} {v : Value} (h : (stResPost f s ts s' sv).denote ρ) (hv : sv.Is ρ v) :
    ρ.postOf f (ts.map (·.denote ρ)) (s.denote ρ) v (s'.denote ρ) := by
  cases sv
  case bool p =>
    obtain ⟨b, rfl, hb⟩ := hv
    simp only [stResPost, Formula.denote] at h
    cases b
    case true => simpa [VTerm.denote, BTerm.denote] using h.1 (hb.mp rfl)
    case false =>
      have hnp : ¬ p.denote ρ := fun hp => by simpa using hb.mpr hp
      simpa [VTerm.denote, BTerm.denote] using h.2 hnp
  all_goals
    simp only [stResPost] at h
    split at h
    case h_2 => exact h.elim
    case h_1 t ht =>
      obtain rfl := asArg_is ht hv
      exact h

/-- The two values after `ρ` are the head and the tail of `v`. -/
theorem cons_fact {ρ : Formula.Env} {v : VTerm} {vh vt : Value} (hb : v.Below ρ.tmps.length)
    (hv : v.denote ρ = .cons vh vt) :
    (Formula.veq v (.cons (.tmp ρ.tmps.length) (.tmp (ρ.tmps.length + 1)))).denote
      ((ρ.pushV vh).pushV vt) := by
  have hp : (ρ.pushV vh).pushV vt = ρ.pushAll [vh, vt] := by
    simp [Formula.Env.pushV, pushAll_append]
  rw [hp]
  simp only [Formula.denote, VTerm.denote]
  rw [VTerm.denote_pushAll ρ _ hb, hv]
  simp [Formula.Env.pushAll]

/-- The value of `.tmp i` is the value of `σ`'s `i`-th numbered value. -/
theorem vtmp_push2 (ρ : Formula.Env) (vh vt : Value) :
    (VTerm.tmp ρ.tmps.length).denote ((ρ.pushV vh).pushV vt) = vh ∧
      (VTerm.tmp (ρ.tmps.length + 1)).denote ((ρ.pushV vh).pushV vt) = vt := by
  simp [VTerm.denote, Formula.Env.pushV, Formula.Env.pushAll]

theorem vtmp_pushV (ρ : Formula.Env) (v : Value) :
    (VTerm.tmp ρ.tmps.length).denote (ρ.pushV v) = v := by
  simp [VTerm.denote, Formula.Env.pushV, Formula.Env.pushAll]


/-- The formula after the step that names the result `v` of a call holds where `v` is the
    new numbered entry. -/
theorem _root_.Diva.Formula.SlotKind.hyp_sound {ρ : Formula.Env} {s : List Step} {P : Formula}
    {v : Value} : ∀ {k : SlotKind}, k.Fits v → (wrap (.hyp k .tt :: s) P).denote ρ →
      (wrap s P).denote (ρ.pushAll [.val v])
  | .int, ⟨r, hv⟩, h => by
    subst hv
    exact h r trivial
  | .bool, ⟨b, hv⟩, h => by
    subst hv
    exact h _ trivial
  | .val, _, h => h v trivial
  | .store, h, _ => h.elim

/-- The numbered entry after `ρ`, as the argument `k.arg`, is the value `v`. -/
theorem _root_.Diva.Formula.SlotKind.arg_denote {ρ : Formula.Env} {v : Value} (ns : List Slot) :
    ∀ {k : SlotKind}, k.Fits v → (k.arg ρ.tmps.length).denote (ρ.pushAll (.val v :: ns)) = v
  | .int, ⟨r, hv⟩ => by
    subst hv
    simp [SlotKind.arg, VTerm.denote, Term.denote, Formula.Env.pushAll, toInt]
  | .bool, ⟨b, hv⟩ => by
    subst hv
    simp [SlotKind.arg, VTerm.denote, BTerm.denote, Formula.Env.pushAll, Formula.toBool]
  | .val, _ => by simp [SlotKind.arg, VTerm.denote, Formula.Env.pushAll]
  | .store, h => h.elim

/-- The numbered entry after `ρ`, as the value `k.sval`, is the value `v`. -/
theorem _root_.Diva.Formula.SlotKind.sval_is {ρ : Formula.Env} {v : Value} (ns : List Slot) :
    ∀ {k : SlotKind}, k.Fits v → (k.sval ρ.tmps.length).Is (ρ.pushAll (.val v :: ns)) v
  | .int, hk => by
    have h := SlotKind.arg_denote (ρ := ρ) ns hk
    simp only [SlotKind.arg, VTerm.denote] at h
    simp only [SlotKind.sval, SVal.Is, h]
  | .bool, ⟨b, hv⟩ => by
    subst hv
    refine ⟨b, rfl, ?_⟩
    simp [isTrue, Formula.denote, BTerm.denote, Formula.Env.pushAll, Formula.toBool]
  | .val, hk => (SlotKind.arg_denote (ρ := ρ) ns hk).symm
  | .store, h => h.elim

theorem _root_.Diva.Formula.SlotKind.sval_below (m : Nat) :
    ∀ k : SlotKind, (k.sval m).Below (m + 1)
  | .int | .val | .store => by simp [SlotKind.sval, SVal.Below, Term.Below, VTerm.Below]
  | .bool => by simp [SlotKind.sval, SVal.Below, isTrue, Formula.Below, BTerm.Below]

theorem stmp_pushS (ρ : Formula.Env) (μ : Store) :
    (STerm.tmp ρ.tmps.length).denote (ρ.pushS μ) = μ := by
  simp [STerm.denote, Formula.Env.pushS, Formula.Env.pushAll]

theorem isOk_ok {o : Outcome} (h : o.isOk = true) : ∃ w, o = .ok w := by
  cases o with
  | ok w => exact ⟨w, rfl⟩
  | err _ => cases h

/-- `r := v` gives `()` when it doesn't fail. -/
theorem assignV_unit {μ : Store} {r v w : Value} (h : (assignV μ r v).1 = .ok w) :
    w = .unit := by
  unfold assignV at h
  split at h
  next =>
    split at h
    next => simpa using h.symm
    next => simp at h
  next => simp at h

/-- `a.(i) <- v` gives `()` when it doesn't fail. -/
theorem setV_unit {μ : Store} {a i v w : Value} (h : (setV μ a i v).1 = .ok w) :
    w = .unit := by
  unfold setV at h
  split at h
  next =>
    split at h
    next =>
      split at h
      next => simpa using h.symm
      next => simp at h
    next => simp at h
  next => simp at h

theorem ctorOp_below {c : Var} {s : SVal} {o : Formula.VOp} {k : Nat} (h : s.ctorOp c = some o)
    (hs : s.Below k) : o.Below k := by
  cases s with
  | unit =>
    simp only [SVal.ctorOp, Option.some.injEq] at h
    subst h
    trivial
  | int t | val t =>
    simp only [SVal.ctorOp, SVal.asArg, Option.map_some, Option.some.injEq] at h
    subst h
    exact hs
  | bool _ | fn _ _ _ _ | never => simp [SVal.ctorOp, SVal.asArg] at h

/-- The operation `s.ctorOp c` gives `c` applied to the value of `s`. -/
theorem ctorOp_denote {c : Var} {s : SVal} {o : Formula.VOp} {ρ : Formula.Env} {v : Value}
    (h : s.ctorOp c = some o) (hv : s.Is ρ v) : o.denote ρ = .ok (.ctor c v) := by
  cases s with
  | unit =>
    simp only [SVal.ctorOp, Option.some.injEq] at h
    subst h
    simp only [SVal.Is] at hv
    subst hv
    rfl
  | int t | val t =>
    simp only [SVal.ctorOp, SVal.asArg, Option.map_some, Option.some.injEq] at h
    subst h
    simp only [SVal.Is] at hv
    subst hv
    rfl
  | bool _ | fn _ _ _ _ | never => simp [SVal.ctorOp, SVal.asArg] at h

theorem ctorOp_not_fn {c : Var} {s : SVal} {o : Formula.VOp} (h : s.ctorOp c = some o) :
    ∀ i c' ts k, s ≠ .fn i c' ts k := by
  rintro i c' ts k rfl
  simp [SVal.ctorOp, SVal.asArg] at h

theorem asList_some {s : SVal} {v : VTerm} (h : s.asList = some v) : s = .val v := by
  cases s with
  | val w =>
    simp only [SVal.asList, Option.some.injEq] at h
    rw [h]
  | int _ | bool _ | unit | fn | never => simp [SVal.asList] at h

/-- The value term of the element `a` of a list. -/
theorem consVal_head {a b : SVal} {x : Formula × SVal} (h : consVal a b = some x) :
    ∃ va vb c, b = .val vb ∧ listCond vb = some c ∧ x = (c, .val (.cons va vb)) ∧
      ((∃ t, a = .int t ∧ va = .int t) ∨ a = .val va) := by
  cases b with
  | val vb =>
    cases hc : listCond vb with
    | none => cases a <;> simp [consVal, SVal.asList, hc] at h
    | some c =>
      cases a with
      | int t =>
        simp only [consVal, SVal.asList, hc, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.some.injEq] at h
        exact ⟨_, vb, c, rfl, hc, h.symm, .inl ⟨t, rfl, rfl⟩⟩
      | val va =>
        simp only [consVal, SVal.asList, hc, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.some.injEq] at h
        exact ⟨va, vb, c, rfl, hc, h.symm, .inr rfl⟩
      | bool _ | unit | fn | never => simp [consVal] at h
  | int _ | bool _ | unit | fn | never => cases a <;> simp [consVal, SVal.asList] at h

theorem consVal_not_fn {a b : SVal} {x : Formula × SVal} (h : consVal a b = some x) :
    (∀ i c ts k, a ≠ .fn i c ts k) ∧ ∀ i c ts k, b ≠ .fn i c ts k := by
  obtain ⟨va, vb, c, rfl, _, _, ha⟩ := consVal_head h
  refine ⟨?_, fun _ _ _ _ => by simp⟩
  rcases ha with ⟨t, rfl, _⟩ | rfl <;> simp

theorem consVal_ok {k : Nat} {a b : SVal} {c : Formula} {v : SVal}
    (h : consVal a b = some (c, v)) (ha : a.Below k) (hb : b.Below k) :
    c.Below k ∧ v.Below k := by
  obtain ⟨va, vb, c', rfl, hc, hx, hva⟩ := consVal_head h
  simp only [Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl⟩ := hx
  have hvb : vb.Below k := hb
  refine ⟨listCond_ok hc hvb, ?_, hvb⟩
  rcases hva with ⟨t, rfl, rfl⟩ | rfl
  · exact ha
  · exact ha

theorem consVal_sound {ρ : Formula.Env} {a b : SVal} {c : Formula} {s : SVal} {va vb : Value}
    (h : consVal a b = some (c, s)) (ha : a.Is ρ va) (hb : b.Is ρ vb) (hc : c.denote ρ) :
    vb.isList = true ∧ s.Is ρ (.cons va vb) := by
  obtain ⟨ta, tb, c', rfl, hl, hx, hta⟩ := consVal_head h
  simp only [Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl⟩ := hx
  simp only [SVal.Is] at hb
  subst hb
  refine ⟨listCond_sound hl hc, ?_⟩
  simp only [SVal.Is, VTerm.denote]
  rcases hta with ⟨t, rfl, rfl⟩ | rfl
  · simp only [SVal.Is] at ha
    rw [ha, VTerm.denote]
  · simp only [SVal.Is] at ha
    rw [ha]

theorem lenVal_some {a : SVal} {x : Formula × SVal} (h : lenVal a = some x) :
    ∃ va c, a = .val va ∧ listCond va = some c ∧ x = (c, .int (.len va)) := by
  cases a with
  | val va =>
    cases hc : listCond va with
    | none => simp [lenVal, SVal.asList, hc] at h
    | some c =>
      simp only [lenVal, SVal.asList, hc, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, Option.some.injEq] at h
      exact ⟨va, c, rfl, hc, h.symm⟩
  | int _ | bool _ | unit | fn | never => simp [lenVal, SVal.asList] at h

theorem lenVal_ok {k : Nat} {a : SVal} {c : Formula} {v : SVal}
    (h : lenVal a = some (c, v)) (ha : a.Below k) : c.Below k ∧ v.Below k := by
  obtain ⟨va, c', rfl, hc, hx⟩ := lenVal_some h
  simp only [Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl⟩ := hx
  exact ⟨listCond_ok hc ha, ha⟩

theorem lenVal_sound {ρ : Formula.Env} {a : SVal} {c : Formula} {s : SVal} {va : Value}
    (h : lenVal a = some (c, s)) (ha : a.Is ρ va) (hc : c.denote ρ) :
    va.isList = true ∧ s.Is ρ (.int va.lengthNat) := by
  obtain ⟨ta, c', rfl, hl, hx⟩ := lenVal_some h
  simp only [Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl⟩ := hx
  simp only [SVal.Is] at ha
  subst ha
  exact ⟨listCond_sound hl hc, by simp [SVal.Is, Term.denote, Value.length]⟩

/-! ### Values used as integers (`intArg`) -/

/-- If the operand that `intArg` gives isn't a function, the value before isn't one. -/
theorem intArg_not_fn {m : Nat} {s : SVal} (h : ∀ i c ts k, (intArg m s).2 ≠ .fn i c ts k) :
    ∀ i c ts k, s ≠ .fn i c ts k := by
  rintro i c ts k rfl
  exact h i c ts k (by simp [intArg])

theorem intArg_ok {m : Nat} {s : SVal} (hs : s.Below m) :
    (intArg m s).2.Below (m + tmps (intArg m s).1) := by
  cases s with
  | val v =>
    cases v with
    | var x | tmp i =>
      simp only [intArg, intSteps, tmps, SVal.Below, Term.Below]
      omega
    | int t => simpa [intArg, tmps, SVal.Below, VTerm.Below] using hs
    | nil | cons a b | ref _ | unit | bool _ => simpa [intArg, tmps] using hs
  | int _ | bool _ | unit | fn _ _ _ _ | never => simpa [intArg, tmps] using hs

/-- The steps `intSteps m u`, where `u` stands for `v`: `v` is an integer `k`, and the
    numbered integer `m` is `k`. -/
theorem intSteps_sound {m : Nat} {u : VTerm} {ρ : Formula.Env} {v : Value} {P : Formula}
    (hm : ρ.tmps.length = m) (hu : u.Below m) (hv : v = u.denote ρ)
    (hw : (wrap (intSteps m u) P).denote ρ) :
    ∃ ns : List Slot, ns.length = 1 ∧ P.denote (ρ.pushAll ns) ∧
      SVal.Is (ρ.pushAll ns) (.int (.tmp m)) v := by
  simp only [intSteps, wrap, Formula.denote] at hw
  obtain ⟨hi, hP⟩ := hw
  rw [← hv] at hi
  cases v with
  | int k =>
    have htmp := tmp_push ρ k
    rw [hm] at htmp
    have hu' : u.denote (ρ.push k) = u.denote ρ :=
      VTerm.denote_pushAll ρ [.int k] (by rw [hm]; exact hu)
    refine ⟨[.int k], rfl, hP k ?_, ?_⟩
    · show u.denote (ρ.push k) = .int ((Term.tmp m).denote (ρ.push k))
      rw [hu', ← hv, htmp]
    · show Value.int k = .int ((Term.tmp m).denote (ρ.push k))
      rw [htmp]
  | _ => simp [Value.isInt] at hi

/-- The steps of `intArg m s` hold, where `s` stands for `v`: after them, the operand that
    `intArg` gives stands for `v`. -/
theorem intArg_sound {m : Nat} {s : SVal} {ρ : Formula.Env} {v : Value} {P : Formula}
    (hm : ρ.tmps.length = m) (hs : s.Below m) (hv : s.Is ρ v)
    (hw : (wrap (intArg m s).1 P).denote ρ) :
    ∃ ns : List Slot, ns.length = tmps (intArg m s).1 ∧ P.denote (ρ.pushAll ns) ∧
      (intArg m s).2.Is (ρ.pushAll ns) v := by
  cases s with
  | val u =>
    cases u with
    | var x => exact intSteps_sound hm hs hv hw
    | tmp i => exact intSteps_sound hm hs hv hw
    | int t =>
      refine ⟨[], rfl, by simpa [intArg, wrap, pushAll_nil] using hw, ?_⟩
      simpa [intArg, pushAll_nil, SVal.Is, VTerm.denote] using hv
    | nil | cons a b | ref _ | unit | bool _ =>
      exact ⟨[], rfl, by simpa [intArg, wrap, pushAll_nil] using hw,
        by simpa [intArg, pushAll_nil] using hv⟩
  | int _ | bool _ | unit | fn _ _ _ _ | never =>
    exact ⟨[], rfl, by simpa [intArg, wrap, pushAll_nil] using hw,
      by simpa [intArg, pushAll_nil] using hv⟩

/-- `intArg_sound` for `intArgIf`. -/
theorem intArgIf_sound {c : Bool} {m : Nat} {s : SVal} {ρ : Formula.Env} {v : Value}
    {P : Formula} (hm : ρ.tmps.length = m) (hs : s.Below m) (hv : s.Is ρ v)
    (hw : (wrap (intArgIf c m s).1 P).denote ρ) :
    ∃ ns : List Slot, ns.length = tmps (intArgIf c m s).1 ∧ P.denote (ρ.pushAll ns) ∧
      (intArgIf c m s).2.Is (ρ.pushAll ns) v := by
  cases c
  · simp only [intArgIf, Bool.false_eq_true, ↓reduceIte] at hw ⊢
    exact ⟨[], rfl, by simpa [wrap, pushAll_nil] using hw, by simpa [pushAll_nil] using hv⟩
  · simp only [intArgIf, ↓reduceIte] at hw ⊢
    exact intArg_sound hm hs hv hw

/-! ### Functions defined by `let rec` -/

/-- `E` with the names `ys`, the values `ws`, as the calls of a function bind its
    parameters. -/
def bindVals : List Var → List Value → Diva.Env → Diva.Env
  | y :: ys, w :: ws, E => bindVals ys ws ((y, w) :: E)
  | _, _, E => E

/-- What `gen` gives for `let rec f x = b in e₂`: the check of the body after all the
    parameters, then the steps of `e₂`. -/
theorem gen_letrec {locals : List (Var × LocalFn)} {fs : List (Var × Option Callable)}
    {σ : List (Var × SVal)} {n : Nat} {st : STerm} {f x : Var} {b e₂ : Expr} {g : Gen}
    (h : gen locals fs σ n st (.letrec f x b e₂) = some g) :
    ∃ l os gb ge, locals.lookup f = some l ∧ outerVals σ l.outer = some os ∧
      fs.lookup f = none ∧ σ.lookup f = none ∧
      (∀ z ∈ x :: (splitLams b).1, z ≠ f ∧ fs.lookup z = none) ∧
      l.kinds.length = (x :: (splitLams b).1).length ∧
      gen locals ((f, some (l.callable (x :: (splitLams b).1).length os)) :: fs)
        (bindParams (x :: (splitLams b).1) l.kinds σ (n + 1))
        (n + 1 + (x :: (splitLams b).1).length) (.tmp n) (splitLams b).2 =
        some gb ∧
      gen locals ((f, some (l.callable (x :: (splitLams b).1).length os)) :: fs)
        σ n st e₂ = some ge ∧
      ge.val.isFn = false ∧
      g = ⟨.check (l.bodyCheck f n (os ++ paramArgs (n + 1) l.kinds) gb) ::
        ge.steps, ge.val, ge.store⟩ := by
  simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, need_eq_some, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨l, hj, os, hos, _, hc, _, hks, gb, hgb, ge, hge, _, hfn, rfl⟩ := h
  rw [genBody_eq σ (n + 1) l.kinds (.tmp n) x b] at hgb
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true, bne_iff_ne,
    ne_eq] at hc
  obtain ⟨⟨hf, hσf⟩, hxs⟩ := hc
  refine ⟨l, os, gb, ge, hj, hos, hf, hσf, ?_, by simpa using hks, hgb, hge,
    by simpa using hfn, rfl⟩
  intro z hz
  exact hxs z hz

/-! ### `gen` -/

theorem asBool_some {s : SVal} {p : Formula} (h : s.asBool = some p) : s = .bool p := by
  cases s with
  | bool q =>
    simp only [SVal.asBool, Option.some.injEq] at h
    rw [h]
  | int _ | unit | val _ | fn | never => simp [SVal.asBool] at h

/-- `asCond` gives `none` for a function. -/
theorem asCond_not_fn {s : SVal} {p : Formula} (h : s.asCond = some p) :
    ∀ i c ts k, s ≠ .fn i c ts k := by
  intro i c ts k hs
  subst hs
  simp [SVal.asCond] at h

/-- The condition that `asCond` gives holds if and only if the value is `true`. -/
theorem asCond_is {s : SVal} {p : Formula} {ρ : Formula.Env} {v : Value}
    (h : s.asCond = some p) (hs : s.Is ρ v) : p.denote ρ ↔ v = .bool true := by
  cases s with
  | bool q =>
    simp only [SVal.asCond, Option.some.injEq] at h
    subst h
    obtain ⟨b, rfl, hb⟩ := hs
    simp only [Value.bool.injEq]
    exact hb.symm
  | val t =>
    simp only [SVal.asCond, Option.some.injEq] at h
    subst h
    subst hs
    simp [Formula.denote, VTerm.denote, BTerm.denote]
  | int _ | unit | fn | never => simp [SVal.asCond] at h

/-! ### Stores -/

/-- The store `st` is still `μ` when numbered values come after. -/
theorem store_pushAll {ρ : Formula.Env} (ns : List Slot) {μ : Store} {st : STerm}
    (hb : st.Below ρ.tmps.length) (h : st.denote ρ = μ) : st.denote (ρ.pushAll ns) = μ := by
  rw [STerm.denote_pushAll ρ ns hb]
  exact h

/-- The store `st` after the numbered values `ns`, then after `ns ++ ms`. -/
theorem store_more {ρ : Formula.Env} {ns ms : List Slot} {μ : Store}
    {st : STerm} (hb : st.Below (ρ.pushAll ns).tmps.length)
    (h : st.denote (ρ.pushAll ns) = μ) : st.denote (ρ.pushAll (ns ++ ms)) = μ := by
  rw [← pushAll_append]
  exact store_pushAll ms hb h

/-- The steps `opSteps s o m`, where `s` is the store `μ` and `m` is the next numbered value:
    `o` gives a value `w` in `μ`, and `P` holds with `w` as the numbered value `m`. -/
theorem opSteps_val {ρ : Formula.Env} {s : STerm} {o : Formula.Op} {m : Nat} {μ : Store}
    {P : Formula} (hm : ρ.tmps.length = m) (hs : s.Below m) (ho : o.Below m)
    (hμ : s.denote ρ = μ) (h : (wrap (opSteps s o m) P).denote ρ) :
    ∃ w, (o.denote ρ μ).1 = .ok w ∧ P.denote (ρ.pushAll [w]) ∧
      (SVal.val (.tmp m)).Is (ρ.pushAll [w]) w ∧ s.denote (ρ.pushAll [w]) = μ ∧
      (STerm.after s o).denote (ρ.pushAll [w]) = (o.denote ρ μ).2 := by
  subst hm
  have hμ' : s.denote ρ = μ := hμ
  simp only [opSteps, wrap] at h
  obtain ⟨hok, h⟩ := h
  change (o.denote ρ (s.denote ρ)).1.isOk = true at hok
  rw [hμ'] at hok
  obtain ⟨w, hw⟩ := isOk_ok hok
  have ht := vtmp_pushV ρ w
  have es : s.denote (ρ.pushAll [w]) = μ := by
    rw [STerm.denote_pushAll _ _ hs, hμ']
  have eo : o.denote (ρ.pushAll [w]) μ = o.denote ρ μ := Op.denote_pushAll _ _ _ ho
  refine ⟨w, hw, h w ?_, ht.symm, es, ?_⟩
  · show (o.denote (ρ.pushAll [w]) (s.denote (ρ.pushAll [w]))).1 =
      .ok ((VTerm.tmp ρ.tmps.length).denote (ρ.pushAll [w]))
    rw [es, eo, hw]
    exact congrArg Outcome.ok ht.symm
  · show (o.denote (ρ.pushAll [w]) (s.denote (ρ.pushAll [w]))).2 = _
    rw [es, eo]

/-- The check `ok s o`, where `s` is the store `μ`: `o` gives a value in `μ`, and `P` holds. -/
theorem check_ok {ρ : Formula.Env} {s : STerm} {o : Formula.Op} {μ : Store} {P : Formula}
    (hμ : s.denote ρ = μ)
    (h : (wrap [.check (.ok s o)] P).denote ρ) :
    ∃ w, (o.denote ρ μ).1 = .ok w ∧ P.denote ρ ∧
      (STerm.after s o).denote ρ = (o.denote ρ μ).2 := by
  have hμ' : s.denote ρ = μ := hμ
  simp only [wrap] at h
  obtain ⟨hok, hP⟩ := h
  change (o.denote ρ (s.denote ρ)).1.isOk = true at hok
  rw [hμ'] at hok
  obtain ⟨w, hw⟩ := isOk_ok hok
  refine ⟨w, hw, hP, ?_⟩
  show (o.denote ρ (s.denote ρ)).2 = _
  rw [hμ']

/-- The steps of the operation `o` on values: `o` gives a value `w`, `P` holds, and `w` is
    the numbered value `m`. -/
theorem vopSteps_val {ρ : Formula.Env} {o : Formula.VOp} {m : Nat} {P : Formula}
    (hm : ρ.tmps.length = m) (ho : o.Below m) (h : (wrap (vopSteps o m) P).denote ρ) :
    ∃ w, o.denote ρ = .ok w ∧ P.denote (ρ.pushAll [w]) ∧
      (SVal.val (.tmp m)).Is (ρ.pushAll [w]) w := by
  subst hm
  simp only [vopSteps, wrap] at h
  obtain ⟨hok, h⟩ := h
  change (o.denote ρ).isOk = true at hok
  obtain ⟨w, hw⟩ := isOk_ok hok
  have ht := vtmp_pushV ρ w
  refine ⟨w, hw, h w ?_, ht.symm⟩
  show o.denote (ρ.pushAll [w]) = .ok ((VTerm.tmp ρ.tmps.length).denote (ρ.pushAll [w]))
  rw [VOp.denote_pushAll _ _ ho, hw]
  exact congrArg Outcome.ok ht.symm

/-- The list `Expr.ofList es` has the size of `es`, so it is smaller than `record es`. -/
theorem sizeOf_ofList (es : List Expr) : sizeOf (Expr.ofList es) = sizeOf es := by
  induction es with
  | nil => rfl
  | cons a as ih => simp only [Expr.ofList, Expr.cons.sizeOf_spec, List.cons.sizeOf_spec, ih]

theorem joinSt_below {k : Nat} {p : Formula} {a b : STerm} (ha : a.Below k) :
    (joinSt k p a b).2.Below (k + tmps (joinSt k p a b).1) := by
  by_cases hab : a = b
  · simp only [joinSt, hab, ↓reduceIte]
    exact hab ▸ ha
  · simp only [joinSt, hab, ↓reduceIte]
    show k < k + (0 + 1)
    omega

/-- After the steps of `joinSt`, its store is the store of the branch that runs. -/
theorem joinSt_sound {ρ : Formula.Env} {k : Nat} {p P : Formula} {a b : STerm}
    {μ : Store} (hl : ρ.tmps.length = k) (hp : p.Below k) (ha : a.Below k)
    (hb : b.Below k) (hs : p.denote ρ ∧ a.denote ρ = μ ∨ ¬ p.denote ρ ∧ b.denote ρ = μ)
    (h : (wrap (joinSt k p a b).1 P).denote ρ) :
    ∃ ns, ns.length = tmps (joinSt k p a b).1 ∧ P.denote (ρ.pushAll ns) ∧
      (joinSt k p a b).2.denote (ρ.pushAll ns) = μ := by
  by_cases hab : a = b
  · subst hab
    simp only [joinSt, ↓reduceIte] at h ⊢
    refine ⟨[], rfl, by rw [pushAll_nil]; exact h, ?_⟩
    rw [pushAll_nil]
    cases hs with
    | inl hs => exact hs.2
    | inr hs => exact hs.2
  · subst hl
    simp only [joinSt, hab, ↓reduceIte, wrap, Formula.denote] at h ⊢
    -- the new store is `μ`
    have hμ : (STerm.tmp ρ.tmps.length).denote (ρ.pushAll [.store μ]) = μ := by
      simp [STerm.denote, Formula.Env.pushAll]
    refine ⟨[.store μ], rfl, h μ ?_, hμ⟩
    rw [hμ, Formula.denote_pushAll [.store μ] ρ hp, STerm.denote_pushAll ρ [.store μ] ha,
      STerm.denote_pushAll ρ [.store μ] hb]
    cases hs with
    | inl hs => exact ⟨fun _ => hs.2.symm, fun hn => absurd hs.1 hn⟩
    | inr hs => exact ⟨fun hy => absurd hy hs.1, fun _ => hs.2.symm⟩

theorem joinValSt_not_fn {m : Nat} {p : Formula} {a b : SVal}
    {x : List Step × SVal} (h : joinValSt m p a b = some x) :
    (∀ i c ts k, a ≠ .fn i c ts k) ∧ ∀ i c ts k, b ≠ .fn i c ts k := by
  unfold joinValSt at h
  split at h
  case h_1 hj => exact joinVal_not_fn hj
  case h_2 =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ta, hta, tb, htb, _⟩ := h
    exact ⟨asArg_not_fn hta, asArg_not_fn htb⟩

theorem joinValSt_ok {m : Nat} {p : Formula} {a b s : SVal} {jv : List Step}
    (h : joinValSt m p a b = some (jv, s)) (hp : p.Below m) (ha : a.Below m)
    (hb : b.Below m) : s.Below (m + tmps jv) := by
  unfold joinValSt at h
  split at h
  case h_1 hj =>
    obtain rfl := Option.some.inj h
    exact joinVal_ok hj hp ha hb
  case h_2 =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨ta, _, tb, _, rfl, rfl⟩ := h
    show m < m + (0 + 1)
    omega

/-- After the steps of `joinValSt`, its value is the value of the branch that runs. -/
theorem joinValSt_sound {ρ : Formula.Env} {p P : Formula} {a b s : SVal} {jv : List Step}
    {v : Value} (h : joinValSt ρ.tmps.length p a b = some (jv, s))
    (hp : p.Below ρ.tmps.length) (ha : a.Below ρ.tmps.length) (hb : b.Below ρ.tmps.length)
    (hab : p.denote ρ ∧ a.Is ρ v ∨ ¬ p.denote ρ ∧ b.Is ρ v) (hw : (wrap jv P).denote ρ) :
    ∃ ns, ns.length = tmps jv ∧ P.denote (ρ.pushAll ns) ∧ s.Is (ρ.pushAll ns) v := by
  unfold joinValSt at h
  split at h
  case h_1 hj =>
    obtain rfl := Option.some.inj h
    exact joinVal_sound hj hp ha hb hab hw
  case h_2 =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨ta, hta, tb, htb, rfl, rfl⟩ := h
    simp only [wrap, Formula.denote] at hw
    -- the new value is `v`
    have hvt : (VTerm.tmp ρ.tmps.length).denote (ρ.pushAll [.val v]) = v := by
      simp [VTerm.denote, Formula.Env.pushAll]
    refine ⟨[.val v], rfl, hw v ?_, hvt.symm⟩
    rw [hvt, Formula.denote_pushAll [.val v] ρ hp, VTerm.denote_pushAll ρ [.val v] (asArg_below hta ha),
      VTerm.denote_pushAll ρ [.val v] (asArg_below htb hb)]
    cases hab with
    | inl h => exact ⟨fun _ => asArg_is hta h.2, fun hn => absurd h.1 hn⟩
    | inr h => exact ⟨fun hy => absurd hy h.1, fun _ => asArg_is htb h.2⟩

theorem joinBranches_not_fn {k : Nat} {p : Formula} {a b : SVal} {sa sb : STerm}
    {x : List Step × SVal × STerm} (h : joinBranches k p a b sa sb = some x) :
    (∀ i c ts k, a ≠ .fn i c ts k) ∧ ∀ i c ts k, b ≠ .fn i c ts k := by
  simp only [joinBranches, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨_, hj, _⟩ := h
  exact joinValSt_not_fn hj

/-- The value after `joinBranches` reads only the numbered entries before it. -/
theorem joinBranches_ok {k : Nat} {p : Formula} {a b s : SVal} {sa sb st : STerm}
    {js : List Step} (h : joinBranches k p a b sa sb = some (js, s, st)) (hp : p.Below k)
    (ha : a.Below k) (hb : b.Below k) : s.Below (k + tmps js) := by
  simp only [joinBranches, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨jv, w⟩, hj, rfl, rfl, rfl⟩ := h
  have hw := joinValSt_ok hj hp ha hb
  simp only [tmps_append]
  exact hw.mono (by omega)

/-- The store after `joinBranches` reads only the numbered entries before it. -/
theorem joinBranches_store_ok {k : Nat} {p : Formula} {a b s : SVal}
    {sa sb st : STerm} {js : List Step} (h : joinBranches k p a b sa sb = some (js, s, st))
    (hsa : sa.Below k) : st.Below (k + tmps js) := by
  simp only [joinBranches, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨jv, w⟩, hj, rfl, rfl, rfl⟩ := h
  simp only [tmps_append]
  refine STerm.Below.mono ?_ (joinSt_below (hsa.mono ?_))
  · omega
  · omega

/-- After the steps of `joinBranches`, its value and its store are those of the branch that
    runs. -/
theorem joinBranches_sound {ρ : Formula.Env} {p P : Formula} {a b s : SVal}
    {sa sb st : STerm} {js : List Step} {v : Value} {μ' : Store}
    (h : joinBranches ρ.tmps.length p a b sa sb = some (js, s, st))
    (hp : p.Below ρ.tmps.length) (ha : a.Below ρ.tmps.length) (hb : b.Below ρ.tmps.length)
    (hsa : sa.Below ρ.tmps.length) (hsb : sb.Below ρ.tmps.length)
    (hab : p.denote ρ ∧ a.Is ρ v ∧ sa.denote ρ = μ' ∨ ¬ p.denote ρ ∧ b.Is ρ v ∧ sb.denote ρ = μ')
    (hw : (wrap js P).denote ρ) :
    ∃ ns, ns.length = tmps js ∧ P.denote (ρ.pushAll ns) ∧ s.Is (ρ.pushAll ns) v ∧
      st.denote (ρ.pushAll ns) = μ' := by
  simp only [joinBranches, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨jv, w⟩, hj, rfl, rfl, rfl⟩ := h
  simp only [wrap_append] at hw
  -- the value: `joinValSt`
  have hab' : p.denote ρ ∧ a.Is ρ v ∨ ¬ p.denote ρ ∧ b.Is ρ v := by
    cases hab with
    | inl h => exact .inl ⟨h.1, h.2.1⟩
    | inr h => exact .inr ⟨h.1, h.2.1⟩
  have hwb := joinValSt_ok hj hp ha hb
  obtain ⟨nv, hlv, hP, hsv⟩ := joinValSt_sound hj hp ha hb hab' hw
  -- the store: `joinSt`
  have hl2 : (ρ.pushAll nv).tmps.length = ρ.tmps.length + tmps jv := by
    rw [length_pushAll, hlv]
  have hp2 : p.denote (ρ.pushAll nv) ↔ p.denote ρ := Formula.denote_pushAll _ ρ hp
  have hs2 : p.denote (ρ.pushAll nv) ∧ sa.denote (ρ.pushAll nv) = μ' ∨
      ¬ p.denote (ρ.pushAll nv) ∧ sb.denote (ρ.pushAll nv) = μ' := by
    cases hab with
    | inl h => exact .inl ⟨hp2.mpr h.1, store_pushAll _ hsa h.2.2⟩
    | inr h => exact .inr ⟨fun h' => h.1 (hp2.mp h'), store_pushAll _ hsb h.2.2⟩
  obtain ⟨nj, hlj, hPj, hsj⟩ := joinSt_sound hl2 (hp.mono (by omega)) (hsa.mono (by omega))
    (hsb.mono (by omega)) hs2 hP
  have hsv' := (SVal.is_pushAll nj (by rw [hl2]; exact hwb)).mpr hsv
  rw [pushAll_append] at hPj hsv' hsj
  refine ⟨nv ++ nj, ?_, hPj, hsv', hsj⟩
  simp only [List.length_append, tmps_append, hlv, hlj]

theorem asList_below {s : SVal} {v : VTerm} {k : Nat} (h : s.asList = some v) (hs : s.Below k) :
    v.Below k := by
  rw [asList_some h] at hs
  exact hs

/-- The value that `gen` gives reads only the numbered integers before it. -/
theorem gen_ok {locals : List (Var × LocalFn)} :
    ∀ {e : Expr} {fs : List (Var × Option Callable)} {σ : List (Var × SVal)} {n : Nat} {st : STerm}
      {g : Gen}, gen locals fs σ n st e = some g → SBelow n σ → g.val.Below (n + tmps g.steps)
  | .int _, _, _, _, _, _, hg, _ => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    trivial
  | .bool b, _, _, _, _, _, hg, _ => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    cases b <;> trivial
  | .unit, _, _, _, _, _, hg, _ => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    trivial
  | .var x, fs, σ, n, _, g, hg, hσ => by
    simp only [gen] at hg
    split at hg
    case h_1 =>
      simp only [Option.some.injEq] at hg
      subst hg
      intro t ht
      simp at ht
    case h_2 => cases hg
    case h_3 =>
      simp only [Option.map_eq_some_iff] at hg
      obtain ⟨s, hs, rfl⟩ := hg
      obtain ⟨y, hy⟩ := lookup_mem hs
      simpa [tmps] using hσ _ hy
  | .binop op a b, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, gb, hgb, ⟨c, v⟩, hbv, rfl⟩ := hg
    have oka := gen_ok hga hσ
    have okb := gen_ok hgb (hσ.mono (Nat.le_add_right _ _))
    -- the operands after `intArg`
    have oia := intArg_ok (m := n + tmps ga.steps + tmps gb.steps) (oka.mono (by omega))
    have oib := intArg_ok
      (m := n + tmps ga.steps + tmps gb.steps + tmps (intArg (n + tmps ga.steps + tmps gb.steps) ga.val).1)
      (okb.mono (by omega))
    have hv := (binVal_ok hbv (oia.mono (by omega)) oib).2
    simp only [tmps_append, tmps]
    exact hv.mono (by omega)
  | .nil, _, _, _, _, _, hg, _ => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    trivial
  | .cons a b, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, gb, hgb, ⟨c, v⟩, hcv, rfl⟩ := hg
    have oka := gen_ok hga hσ
    have okb := gen_ok hgb (hσ.mono (Nat.le_add_right _ _))
    have hv := (consVal_ok hcv (oka.mono (by omega)) okb).2
    simp only [tmps_append, tmps]
    exact hv.mono (by omega)
  | .listLen a, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, ⟨c, v⟩, hlv, rfl⟩ := hg
    have hv := (lenVal_ok hlv (gen_ok hga hσ)).2
    simp only [tmps_append, tmps]
    exact hv
  | .matchList s a x xs b, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨_, _, gs, hgs, v, hv, cl, _, ga, hga, gb, hgb, ⟨js, w, s'⟩, hj, rfl⟩ := hg
    have oks := gen_ok hgs hσ
    rw [asList_some hv] at oks
    have oka := gen_ok hga (hσ.mono (Nat.le_add_right _ _))
    have hσb : SBelow (n + tmps gs.steps + tmps ga.steps + 2)
        ((xs, .val (.tmp (n + tmps gs.steps + tmps ga.steps + 1))) ::
          (x, .val (.tmp (n + tmps gs.steps + tmps ga.steps))) :: σ) :=
      SBelow.cons (show _ < _ by omega) (SBelow.cons (show _ < _ by omega) (hσ.mono (by omega)))
    have okb := gen_ok hgb hσb
    have hpb : (Formula.veq v .nil).Below (n + tmps gs.steps + tmps ga.steps + 2 + tmps gb.steps) :=
      ⟨oks.mono (by omega), trivial⟩
    have hv' := joinBranches_ok hj hpb (oka.mono (by omega)) okb
    simp only [tmps_append, tmps, tmps_guard]
    exact hv'.mono (by omega)
  | .letin x a b, fs, σ, n, _, g, hg, hσ => by
    simp only [gen] at hg
    split at hg
    case isTrue => cases hg
    case isFalse =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
      obtain ⟨ga, hga, hg⟩ := hg
      have oka := gen_ok hga hσ
      split at hg
      case h_1 =>
        simp only [Option.pure_def, Option.some.injEq] at hg
        subst hg
        trivial
      case h_2 =>
        simp only [Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at hg
        obtain ⟨⟨hx, sx⟩, hnv, gb, hgb, rfl⟩ := hg
        have hxb := nameVal_ok hnv oka
        have okb := gen_ok hgb (SBelow.cons hxb (hσ.mono (by omega)))
        simp only [tmps_append]
        exact okb.mono (by dsimp only; omega)
  | .ite c t e, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gc, hgc, p, hp, gt, hgt, ge, hge, ⟨js, v, s⟩, hj, rfl⟩ := hg
    have okc := gen_ok hgc hσ
    have okt := gen_ok hgt (hσ.mono (by omega))
    have oke := gen_ok hge (hσ.mono (by omega))
    have hpb : p.Below (n + tmps gc.steps) := by
      rw [asBool_some hp] at okc
      exact okc
    simp only [tmps_append, tmps_guard]
    exact (joinBranches_ok hj (hpb.mono (by omega)) (okt.mono (by omega)) oke).mono (by omega)
  | .assert c, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gc, hgc, p, hp, rfl⟩ := hg
    exact assertVal_below _ p
  | .app f a, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨gf, hgf, ga, hga, hg⟩ := hg
    have okf := gen_ok hgf hσ
    have oka := gen_ok hga (hσ.mono (Nat.le_add_right _ _))
    split at hg
    case h_1 c ts t hf ha =>
      simp only [Option.some.injEq] at hg
      subst hg
      simp only [tmps_append, tmps]
      exact (SlotKind.sval_below _ _).mono (by omega)
    case h_2 i c ts k t hf ha =>
      simp only [Option.some.injEq] at hg
      subst hg
      rw [hf] at okf
      have oka' := asArg_below ha oka
      simp only [tmps_append]
      intro u hu
      simp only [List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact (okf u hu).mono (by omega)
      · exact oka'.mono (by omega)
    case h_3 => cases hg
  | .letrec f x b e₂, fs, σ, n, _, g, hg, hσ => by
    obtain ⟨l, os, gb, ge, -, -, -, -, -, -, -, hge, -, rfl⟩ := gen_letrec hg
    simpa [tmps] using gen_ok hge hσ
  | .ref _ e, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ge, -, v, -, rfl⟩ := hg
    simp only [tmps_append, tmps, opSteps, SVal.Below, VTerm.Below]
    omega
  | .deref r, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gr, -, v, -, rfl⟩ := hg
    simp only [tmps_append, tmps, opSteps, SVal.Below, VTerm.Below]
    omega
  | .assign r e, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gr, -, ge, -, vr, -, v, -, rfl⟩ := hg
    trivial
  | .alloc _ k e, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gk, -, ge, -, vk, -, v, -, rfl⟩ := hg
    simp only [tmps_append, tmps, opSteps, SVal.Below, VTerm.Below]
    omega
  | .get a i, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, -, gi, -, va, -, vi, -, rfl⟩ := hg
    simp only [tmps_append, tmps, opSteps, SVal.Below, VTerm.Below]
    omega
  | .set a i e, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, -, gi, -, ge, -, va, -, vi, -, v, -, rfl⟩ := hg
    trivial
  | .len a, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, -, v, -, rfl⟩ := hg
    simp only [tmps_append, tmps, opSteps, SVal.Below, VTerm.Below]
    omega
  | .ctor c e, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ge, -, o, -, rfl⟩ := hg
    simp only [tmps_append, tmps, SVal.Below, VTerm.Below]
    omega
  | .ctorCase s c x hit miss, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨_, _, gs, hgs, v, hv, gh, hgh, gm, hgm, ⟨js, w, s'⟩, hj, rfl⟩ := hg
    have oks := gen_ok hgs hσ
    rw [asList_some hv] at oks
    have hσh : SBelow (n + tmps gs.steps + 1) ((x, .val (.tmp (n + tmps gs.steps))) :: σ) :=
      SBelow.cons (show _ < _ by omega) (hσ.mono (by omega))
    have okh := gen_ok hgh hσh
    have okm := gen_ok hgm (hσ.mono (by omega))
    have hpb : (Formula.vok (.payload c v)).Below
        (n + tmps gs.steps + 1 + tmps gh.steps + tmps gm.steps) := oks.mono (by omega)
    have hv' := joinBranches_ok hj hpb (okh.mono (by omega)) okm
    simp only [tmps_append, tmps, tmps_guard]
    exact hv'.mono (by omega)
  | .record es, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gl, -, l, -, rfl⟩ := hg
    simp only [tmps_append, tmps, SVal.Below, VTerm.Below]
    omega
  | .field e i, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ge, -, v, -, rfl⟩ := hg
    simp only [tmps_append, tmps, vopSteps, SVal.Below, VTerm.Below]
    omega
  | .setField e i w, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ge, -, gw, -, v, -, u, -, rfl⟩ := hg
    simp only [tmps_append, tmps, vopSteps, SVal.Below, VTerm.Below]
    omega
  | .lam .., _, _, _, _, _, hg, _
  | .letand .., _, _, _, _, _, hg, _ => by simp [gen] at hg
  | .raise _, _, _, _, _, _, hg, _ => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    trivial
  | .tryw e _ _, _, _, _, _, _, hg, hσ => by
    simp only [gen] at hg
    exact gen_ok hg hσ

/-- The store that `gen` gives reads only the numbered values before it. -/
theorem gen_store_ok {locals : List (Var × LocalFn)} :
    ∀ {e : Expr} {fs : List (Var × Option Callable)} {σ : List (Var × SVal)} {n : Nat}
      {st : STerm} {g : Gen}, gen locals fs σ n st e = some g → SBelow n σ →
      st.Below n → g.store.Below (n + tmps g.steps)
  | .int _, _, _, _, _, _, hg, _, hst | .unit, _, _, _, _, _, hg, _, hst
  | .nil, _, _, _, _, _, hg, _, hst => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    exact hst
  | .bool _, _, _, _, _, _, hg, _, hst => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    exact hst
  | .var x, fs, σ, n, _, g, hg, _, hst => by
    simp only [gen] at hg
    split at hg
    case h_1 =>
      simp only [Option.some.injEq] at hg
      subst hg
      exact hst
    case h_2 => cases hg
    case h_3 =>
      simp only [Option.map_eq_some_iff] at hg
      obtain ⟨s, _, rfl⟩ := hg
      exact hst
  | .binop op a b, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, gb, hgb, ⟨c, v⟩, _, rfl⟩ := hg
    have sa := gen_store_ok hga hσ hst
    have sb := gen_store_ok hgb (hσ.mono (Nat.le_add_right _ _)) sa
    simp only [tmps_append, tmps]
    exact sb.mono (by omega)
  | .cons a b, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, gb, hgb, ⟨c, v⟩, _, rfl⟩ := hg
    have sa := gen_store_ok hga hσ hst
    have sb := gen_store_ok hgb (hσ.mono (Nat.le_add_right _ _)) sa
    simp only [tmps_append, tmps]
    exact sb.mono (by omega)
  | .listLen a, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, ⟨c, v⟩, _, rfl⟩ := hg
    have sa := gen_store_ok hga hσ hst
    simp only [tmps_append, tmps]
    exact sa
  | .matchList s a x xs b, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨_, _, gs, hgs, v, hv, cl, _, ga, hga, gb, hgb, ⟨js, w, s'⟩, hj, rfl⟩ := hg
    have ss := gen_store_ok hgs hσ hst
    have sa := gen_store_ok hga (hσ.mono (Nat.le_add_right _ _)) ss
    simp only [tmps_append, tmps, tmps_guard]
    exact (joinBranches_store_ok hj (sa.mono (by omega))).mono (by omega)
  | .letin x a b, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen] at hg
    split at hg
    case isTrue => cases hg
    case isFalse =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
      obtain ⟨ga, hga, hg⟩ := hg
      have oka := gen_ok hga hσ
      have sa := gen_store_ok hga hσ hst
      split at hg
      case h_1 =>
        simp only [Option.pure_def, Option.some.injEq] at hg
        subst hg
        exact sa
      case h_2 =>
        simp only [Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at hg
        obtain ⟨⟨hx, sx⟩, hnv, gb, hgb, rfl⟩ := hg
        have hxb := nameVal_ok hnv oka
        have sb := gen_store_ok hgb (SBelow.cons hxb (hσ.mono (by omega))) (sa.mono (by omega))
        simp only [tmps_append]
        exact sb.mono (by dsimp only; omega)
  | .ite c t e, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gc, hgc, p, hp, gt, hgt, ge, hge, ⟨js, v, s⟩, hj, rfl⟩ := hg
    have sc := gen_store_ok hgc hσ hst
    have st := gen_store_ok hgt (hσ.mono (by omega)) sc
    simp only [tmps_append, tmps_guard]
    exact (joinBranches_store_ok hj (st.mono (by omega))).mono (by omega)
  | .assert c, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gc, hgc, p, hp, rfl⟩ := hg
    have sc := gen_store_ok hgc hσ hst
    simp only [tmps_append, tmps]
    exact sc
  | .ref _ e, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ge, hge, v, hv, rfl⟩ := hg
    have se := gen_store_ok hge hσ hst
    have oke := asArg_below hv (gen_ok hge hσ)
    simp only [tmps_append, tmps, opSteps]
    exact ⟨STerm.Below.mono (by omega) se, VTerm.Below.mono (by omega) oke⟩
  | .deref r, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gr, hgr, vr, _, rfl⟩ := hg
    have sr := gen_store_ok hgr hσ hst
    simp only [tmps_append, tmps, opSteps]
    exact STerm.Below.mono (by omega) sr
  | .assign r e, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gr, hgr, ge, hge, vr, hvr, v, hv, rfl⟩ := hg
    have sr := gen_store_ok hgr hσ hst
    have se := gen_store_ok hge (hσ.mono (Nat.le_add_right _ _)) sr
    have okr := asList_below hvr (gen_ok hgr hσ)
    have oke := asArg_below hv (gen_ok hge (hσ.mono (Nat.le_add_right _ _)))
    simp only [tmps_append, tmps]
    exact ⟨STerm.Below.mono (by omega) se, VTerm.Below.mono (by omega) okr,
      VTerm.Below.mono (by omega) oke⟩
  | .alloc _ k e, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gk, hgk, ge, hge, vk, hvk, v, hv, rfl⟩ := hg
    have sk := gen_store_ok hgk hσ hst
    have se := gen_store_ok hge (hσ.mono (Nat.le_add_right _ _)) sk
    have okk := asArg_below hvk (gen_ok hgk hσ)
    have oke := asArg_below hv (gen_ok hge (hσ.mono (Nat.le_add_right _ _)))
    simp only [tmps_append, tmps, opSteps]
    exact ⟨STerm.Below.mono (by omega) se, VTerm.Below.mono (by omega) okk,
      VTerm.Below.mono (by omega) oke⟩
  | .get a i, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, gi, hgi, va, _, vi, _, rfl⟩ := hg
    have sa := gen_store_ok hga hσ hst
    have si := gen_store_ok hgi (hσ.mono (Nat.le_add_right _ _)) sa
    simp only [tmps_append, tmps, opSteps]
    exact STerm.Below.mono (by omega) si
  | .set a i e, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, gi, hgi, ge, hge, va, hva, vi, hvi, v, hv, rfl⟩ := hg
    have sa := gen_store_ok hga hσ hst
    have si := gen_store_ok hgi (hσ.mono (Nat.le_add_right _ _)) sa
    have se := gen_store_ok hge (hσ.mono (by omega)) si
    have oka := asList_below hva (gen_ok hga hσ)
    have oki := asArg_below hvi (gen_ok hgi (hσ.mono (Nat.le_add_right _ _)))
    have oke := asArg_below hv (gen_ok hge (hσ.mono (by omega)))
    simp only [tmps_append, tmps]
    exact ⟨STerm.Below.mono (by omega) se, VTerm.Below.mono (by omega) oka,
      VTerm.Below.mono (by omega) oki, VTerm.Below.mono (by omega) oke⟩
  | .len a, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, va, _, rfl⟩ := hg
    have sa := gen_store_ok hga hσ hst
    simp only [tmps_append, tmps, opSteps]
    exact STerm.Below.mono (by omega) sa
  | .app f a, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨gf, hgf, ga, hga, hg⟩ := hg
    have sf := gen_store_ok hgf hσ hst
    have sa := gen_store_ok hga (hσ.mono (Nat.le_add_right _ _)) sf
    split at hg
    case h_1 c ts t hf ha =>
      simp only [Option.some.injEq] at hg
      subst hg
      simp only [tmps_append, tmps]
      show STerm.Below _ (.tmp _)
      simp only [STerm.Below]
      omega
    case h_2 =>
      simp only [Option.some.injEq] at hg
      subst hg
      simp only [tmps_append]
      exact sa.mono (by omega)
    case h_3 => cases hg
  | .letrec f x b e₂, fs, σ, n, _, g, hg, hσ, hst => by
    obtain ⟨l, os, gb, ge, -, -, -, -, -, -, -, hge, -, rfl⟩ := gen_letrec hg
    simpa [tmps] using gen_store_ok hge hσ hst
  | .ctor c e, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ge, hge, o, -, rfl⟩ := hg
    have se := gen_store_ok hge hσ hst
    simp only [tmps_append, tmps]
    exact se.mono (by omega)
  | .ctorCase s c x hit miss, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨_, _, gs, hgs, v, hv, gh, hgh, gm, hgm, ⟨js, w, s'⟩, hj, rfl⟩ := hg
    have hσh : SBelow (n + tmps gs.steps + 1) ((x, .val (.tmp (n + tmps gs.steps))) :: σ) :=
      SBelow.cons (show _ < _ by omega) (hσ.mono (by omega))
    have ss := gen_store_ok hgs hσ hst
    have sh := gen_store_ok hgh hσh (ss.mono (by omega))
    simp only [tmps_append, tmps, tmps_guard]
    exact (joinBranches_store_ok hj (sh.mono (by omega))).mono (by omega)
  | .record es, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gl, hgl, l, -, rfl⟩ := hg
    rw [genList_eq] at hgl
    have := sizeOf_ofList es
    have sl := gen_store_ok hgl hσ hst
    simp only [tmps_append, tmps]
    exact sl.mono (by omega)
  | .field e i, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ge, hge, v, -, rfl⟩ := hg
    have se := gen_store_ok hge hσ hst
    simp only [tmps_append, tmps, vopSteps]
    exact se.mono (by omega)
  | .setField e i w, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ge, hge, gw, hgw, v, -, u, -, rfl⟩ := hg
    have se := gen_store_ok hge hσ hst
    have sw := gen_store_ok hgw (hσ.mono (Nat.le_add_right _ _)) se
    simp only [tmps_append, tmps, vopSteps]
    exact sw.mono (by omega)
  | .lam .., _, _, _, _, _, hg, _, _
  | .letand .., _, _, _, _, _, hg, _, _ => by simp [gen] at hg
  | .raise _, _, _, n, _, _, hg, _, hst => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    simpa [tmps] using hst
  | .tryw e _ _, _, _, _, _, _, hg, hσ, hst => by
    simp only [gen] at hg
    exact gen_store_ok hg hσ hst
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals omega


/-! ### The soundness of `let rec` -/

/-- The values `outer` of a local function are the values of its names `ys`. -/
theorem outerVals_ok {σ : List (Var × SVal)} {ρ : Diva.Env} {ρF : Formula.Env}
    (hag : Agree σ ρ ρF) (hσ : SBelow ρF.tmps.length σ) :
    ∀ {ys : List Var} {os : List VTerm}, outerVals σ ys = some os →
      Lookups ρ ys (os.map (·.denote ρF)) ∧ ∀ t ∈ os, t.Below ρF.tmps.length
  | [], os, h => by
    simp only [outerVals, Option.some.injEq] at h
    subst h
    exact ⟨trivial, fun t ht => by simp at ht⟩
  | y :: ys, os, h => by
    simp only [outerVals, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨s, hs, t, ht, ts, hts, rfl⟩ := h
    obtain ⟨hl, hb⟩ := outerVals_ok hag hσ hts
    obtain ⟨v, hv, hvs⟩ := hag y s hs
    obtain ⟨z, hz⟩ := lookup_mem hs
    refine ⟨⟨by rw [hv, asArg_is ht hvs], hl⟩, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact asArg_below ht (hσ _ hz)
    · exact hb u hu

/-- A name that `σ` doesn't have, in front of `ρ`. -/
theorem Agree.cons_none {σ : List (Var × SVal)} {ρ : Diva.Env} {ρF : Formula.Env} {f : Var}
    {v : Value} (h : Agree σ ρ ρF) (hf : σ.lookup f = none) : Agree σ ((f, v) :: ρ) ρF := by
  intro y s hs
  have hyf : (y == f) = false := by
    cases hyf : (y == f)
    · rfl
    · rw [beq_iff_eq.mp hyf, hf] at hs
      cases hs
  simp only [List.lookup, hyf]
  exact h y s hs

/-- What a value that isn't a function stands for doesn't depend on `Γ`. -/
theorem SVal.Of.of_not_isFn {Γ Γ' : List RecFun} {ρ : Formula.Env} {c : Callee} :
    ∀ {s : SVal}, s.isFn = false → s.Of Γ' ρ c → s.Of Γ ρ c
  | .int _, _, h | .bool _, _, h | .unit, _, h | .val _, _, h => h
  | .fn .., hs, _ => by simp [SVal.isFn] at hs

/-- The parameters `zs` hold the values `vs`, the arguments `paramArgs m ks`. -/
theorem agree_bind {R : Formula.Env} :
    ∀ (zs : List Var) (ks : List SlotKind) (vs : List Value) (σ : List (Var × SVal))
      (E : Diva.Env) (m : Nat), zs.length = vs.length →
      (paramArgs m ks).map (·.denote R) = vs →
      Agree σ E R → Agree (bindParams zs ks σ m) (bindVals zs vs E) R
  | [], _, _, _, _, _, _, _, h => h
  | z :: zs, k :: ks, v :: vs, σ, E, m, hl, ht, h => by
    simp only [paramArgs, List.map_cons, List.cons.injEq] at ht
    simp only [bindParams, bindVals, List.headD_cons, List.tail_cons]
    refine agree_bind zs ks vs _ _ (m + 1) (by simpa using hl) ht.2 (h.cons ?_)
    rw [← ht.1]
    cases k
    case bool => exact ⟨_, rfl, Iff.rfl⟩
    all_goals rfl
  | _ :: _, [], _ :: _, _, _, _, _, ht, _ => by simp [paramArgs] at ht
  | _ :: _, _, [], _, _, _, hl, _, _ => by simp at hl

theorem sbelow_bind {k : Nat} :
    ∀ (zs : List Var) (ks : List SlotKind) (σ : List (Var × SVal)) (m : Nat), SBelow k σ →
      m + zs.length ≤ k → SBelow k (bindParams zs ks σ m)
  | [], _, _, _, h, _ => h
  | z :: zs, ks, σ, m, h, hk => by
    simp only [bindParams]
    refine sbelow_bind zs ks.tail _ (m + 1) (SBelow.cons ?_ h) (by simp at hk; omega)
    have hm : m < k := by
      simp at hk
      omega
    cases ks.headD .int
    case bool => simpa [SlotKind.sval, SVal.Below, isTrue, Formula.Below, BTerm.Below] using hm
    all_goals exact hm

/-- Parameters that aren't names of functions of `fs` leave the functions as they are. -/
theorem funsOk_bind {ρF : Formula.Env} {Γ : List RecFun} {fs : List (Var × Option Callable)} :
    ∀ (zs : List Var) (ws : List Value) (E : Diva.Env), (∀ z ∈ zs, fs.lookup z = none) →
      FunsOk E ρF Γ fs → FunsOk (bindVals zs ws E) ρF Γ fs
  | z :: zs, w :: ws, E, hz, h => by
    simp only [bindVals]
    exact funsOk_bind zs ws _ (fun z' hz' => hz z' (List.mem_cons_of_mem _ hz'))
      (h.cons (hz z (List.mem_cons_self ..)))
  | [], _, _, _, h | _ :: _, [], _, _, h => h

/-- `∀` over parameters of the kinds `ks`: `p` holds for any values of these kinds. -/
theorem forallParams_denote {p : Formula} :
    ∀ {ks : List SlotKind} {ρ : Formula.Env}, (forallParams ks p).denote ρ →
      ∀ vs : List Value, KindsHold ks vs → p.denote (ρ.pushAll (vs.map .val))
  | [], ρ, h, [], _ => by rw [List.map_nil, pushAll_nil]; exact h
  | .int :: _, ρ, h, _ :: vs, ⟨⟨n, rfl⟩, hk⟩ => by
    rw [List.map_cons, ← push_pushAll]
    exact forallParams_denote (h n trivial) vs hk
  | .bool :: _, ρ, h, _ :: vs, ⟨⟨b, rfl⟩, hk⟩ => by
    rw [List.map_cons, ← pushV_pushAll]
    exact forallParams_denote (h b trivial) vs hk
  | .val :: _, ρ, h, v :: vs, ⟨_, hk⟩ => by
    rw [List.map_cons, ← pushV_pushAll]
    exact forallParams_denote (h v trivial) vs hk
  | .store :: _, _, _, _ :: _, ⟨hk, _⟩ => hk.elim
  | [], _, _, _ :: _, hk | _ :: _, _, _, [], hk => hk.elim

/-- The values `vs` of the kinds `ks`, from the numbered entry `n` on, are the arguments
    `paramArgs n ks`. -/
theorem paramArgs_denote : ∀ {ks : List SlotKind} {vs : List Value} {ρ : Formula.Env} {n : Nat},
    ρ.tmps.length = n → KindsHold ks vs →
      (paramArgs n ks).map (·.denote (ρ.pushAll (vs.map .val))) = vs
  | [], [], _, _, _, _ => rfl
  | k :: ks, v :: vs, ρ, n, hn, ⟨hk, hks⟩ => by
    rw [paramArgs, List.map_cons, List.map_cons]
    have hv : (ρ.pushAll (.val v :: vs.map .val)).tmps.getD n (.val .unit) = .val v := by
      simp [Formula.Env.pushAll, List.getD_eq_getElem?_getD, hn]
    have htl := paramArgs_denote (ks := ks) (vs := vs) (ρ := ρ.pushV v) (n := n + 1)
      (by rw [length_pushV, hn]) hks
    rw [pushV_pushAll] at htl
    rw [htl]
    congr 1
    cases k
    case int =>
      obtain ⟨m, rfl⟩ := hk
      simp only [SlotKind.arg, VTerm.denote, Term.denote, hv, Slot.value, toInt]
    case bool =>
      obtain ⟨b, rfl⟩ := hk
      simp only [SlotKind.arg, VTerm.denote, BTerm.denote, hv, Slot.value, Formula.toBool]
    case val => simp only [SlotKind.arg, VTerm.denote, hv, Slot.value]
    case store => exact hk.elim
  | [], _ :: _, _, _, _, hk | _ :: _, [], _, _, _, hk => hk.elim

/-- `KindsHold` gives one value for each kind. -/
theorem KindsHold.length : ∀ {ks : List SlotKind} {vs : List Value}, KindsHold ks vs →
    vs.length = ks.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => by simp [KindsHold.length h]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem paramArgs_below : ∀ {n : Nat} {ks : List SlotKind},
    ∀ t ∈ paramArgs n ks, t.Below (n + ks.length)
  | _, [], t, ht => by simp [paramArgs] at ht
  | n, k :: ks, t, ht => by
    simp only [paramArgs, List.mem_cons] at ht
    rcases ht with rfl | ht
    · have hn : n < n + (k :: ks).length := by simp
      cases k
      all_goals exact hn
    · have h := paramArgs_below t ht
      simp only [List.length_cons]
      rw [show n + (ks.length + 1) = n + 1 + ks.length by omega]
      exact h

/-- `wpBody` of `b`, from `wp` of its body after all its parameters, for all their
    arguments `ws`. -/
theorem wpBody_of_all {S : Contracts} {Γ : List RecFun} {sp : FunSpec} :
    ∀ (b : Expr) (vs : List Value) (E : Diva.Env),
      (∀ ws : List Value, ws.length = (splitLams b).1.length → ∀ μ, sp.pre (vs ++ ws) μ →
        wp S Γ (splitLams b).2 (fun c μ' => sp.post (vs ++ ws) μ c.value μ')
          (bindVals (splitLams b).1 ws E) μ) →
      wpBody S Γ sp vs E b
  | .lam y e, vs, E, h => by
    show ∀ v, wpBody S Γ sp (vs ++ [v]) ((y, v) :: E) e
    intro v
    refine wpBody_of_all e (vs ++ [v]) ((y, v) :: E) fun ws hws μ hpre => ?_
    have := h (v :: ws) (by simp [splitLams, hws]) μ (by simpa using hpre)
    simpa [splitLams, bindVals] using this
  | .int _, vs, E, h | .bool _, vs, E, h | .unit, vs, E, h | .var _, vs, E, h
  | .app .., vs, E, h | .letin .., vs, E, h | .letrec .., vs, E, h | .letand .., vs, E, h
  | .binop .., vs, E, h | .ite .., vs, E, h | .assert .., vs, E, h | .nil, vs, E, h
  | .cons .., vs, E, h | .matchList .., vs, E, h | .alloc .., vs, E, h | .get .., vs, E, h
  | .set .., vs, E, h | .len .., vs, E, h | .listLen .., vs, E, h | .ref .., vs, E, h
  | .deref .., vs, E, h | .assign .., vs, E, h | .ctor .., vs, E, h | .raise .., vs, E, h
  | .tryw .., vs, E, h | .ctorCase .., vs, E, h | .record .., vs, E, h | .field .., vs, E, h
  | .setField .., vs, E, h => by
    intro μ hpre
    simpa [splitLams, bindVals] using h [] rfl μ (by simpa using hpre)

/-- The body of a function is smaller than the function. -/
theorem sizeOf_splitLams (e : Expr) : sizeOf (splitLams e).2 ≤ sizeOf e := by
  induction e with
  | lam y b ih =>
    simp only [splitLams]
    simp
    omega
  | _ => simp [splitLams]

/-- `gen` is sound: if `P` holds after the steps of `e` in `ρF`, and `P` with the value of
    `e` gives `K`, then `wp` of `e` holds for `K`. -/
theorem gen_sound {S : Contracts} {locals : List (Var × LocalFn)} :
    ∀ {e : Expr} {Γ : List RecFun} {fs : List (Var × Option Callable)} {σ : List (Var × SVal)}
      {n : Nat} {st : STerm} {g : Gen}, gen locals fs σ n st e = some g →
    ∀ {ρF : Formula.Env} {ρ : Diva.Env} {μ : Store} {K : CPost} {P : Formula},
      FunsOk ρ ρF Γ fs → LocalsOk S locals ρF → ρF.tmps.length = n → Agree σ ρ ρF → SBelow n σ →
      st.Below n → st.denote ρF = μ →
      (wrap g.steps P).denote ρF →
      (∀ ns c μ', ns.length = tmps g.steps → P.denote (ρF.pushAll ns) →
        g.val.Of Γ (ρF.pushAll ns) c → g.store.denote (ρF.pushAll ns) = μ' → K c μ') →
      wp S Γ e K ρ μ
  | .int k, Γ, fs, _, _, _, _, hg, ρF, _, μ, _, _, _, _, _, _, _, _, hst, hw, hK => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    simp only [wp]
    exact hK [] _ μ rfl (by rw [pushAll_nil]; exact hw) (SVal.of_val rfl) (by rw [pushAll_nil]; exact hst)
  | .bool b, Γ, fs, _, _, _, _, hg, ρF, _, μ, _, _, _, _, _, _, _, _, hst, hw, hK => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    simp only [wp]
    exact hK [] _ μ rfl (by rw [pushAll_nil]; exact hw)
      (SVal.of_val ⟨b, rfl, by cases b <;> simp [Formula.denote]⟩) (by rw [pushAll_nil]; exact hst)
  | .unit, Γ, fs, _, _, _, _, hg, ρF, _, μ, _, _, _, _, _, _, _, _, hst, hw, hK => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    simp only [wp]
    exact hK [] _ μ rfl (by rw [pushAll_nil]; exact hw) (SVal.of_val rfl) (by rw [pushAll_nil]; exact hst)
  | .var x, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, _, _, hag, _, _, hst, hw, hK => by
    simp only [gen] at hg
    split at hg
    case h_1 c hx =>
      simp only [Option.some.injEq] at hg
      subst hg
      obtain ⟨g', hfind, hk, hl, hb, hc⟩ := hfs.found hx
      simp only [wp, hfind]
      refine ⟨hl, hK [] (.start g') μ rfl (by rw [pushAll_nil]; exact hw) ?_
        (by rw [pushAll_nil]; exact hst)⟩
      rw [pushAll_nil]
      exact ⟨g', hfind, rfl, hk.symm, rfl, hb, hc⟩
    case h_2 => cases hg
    case h_3 hx =>
      simp only [Option.map_eq_some_iff] at hg
      obtain ⟨s, hs, rfl⟩ := hg
      obtain ⟨v, hv, his⟩ := hag x s hs
      simp only [wp, hfs.absent hx]
      exact ⟨v, hv, hK [] (.val v) μ rfl (by rw [pushAll_nil]; exact hw)
        (SVal.of_val (by rw [pushAll_nil]; exact his)) (by rw [pushAll_nil]; exact hst)⟩
  | .binop op a b, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, gb, hgb, ⟨c, sv⟩, hbv, rfl⟩ := hg
    have oka := gen_ok hga hσ
    have okb := gen_ok hgb (hσ.mono (Nat.le_add_right _ _))
    obtain ⟨hna, hnb⟩ := binVal_not_fn hbv
    simp only [wrap_append] at hw
    simp only [wp]
    have sa := gen_store_ok hga hσ hsb
    have sb := gen_store_ok hgb (hσ.mono (Nat.le_add_right _ _)) sa
    refine gen_sound hga hfs hL hn hag hσ hsb hst hw fun na ca μ₁ hla hwa hca hsa => ?_
    obtain ⟨va, rfl, hva⟩ := SVal.of_not_fn hca (intArg_not_fn hna)
    have hl1 : (ρF.pushAll na).tmps.length = n + tmps ga.steps := by
      rw [length_pushAll, hn, hla]
    refine gen_sound hgb (hfs.pushAll na) (hL.pushAll na) hl1 (hag.pushAll (by rw [hn]; exact hσ) na)
      (hσ.mono (Nat.le_add_right _ _)) sa hsa hwa
      fun nb cb μ₂ hlb hwb hcb hsb2 => ?_
    obtain ⟨vb, rfl, hvb⟩ := SVal.of_not_fn hcb (intArg_not_fn hnb)
    have hl2 : ((ρF.pushAll na).pushAll nb).tmps.length = n + tmps ga.steps + tmps gb.steps := by
      rw [length_pushAll, hl1, hlb]
    have hva' := (SVal.is_pushAll nb (by rw [hl1]; exact oka)).mpr hva
    -- the first operand as an integer
    obtain ⟨ns1, hl1', hw1, hia⟩ := intArg_sound hl2 (oka.mono (by omega)) hva' hwb
    have hl3 : (((ρF.pushAll na).pushAll nb).pushAll ns1).tmps.length =
        n + tmps ga.steps + tmps gb.steps +
          tmps (intArg (n + tmps ga.steps + tmps gb.steps) ga.val).1 := by
      rw [length_pushAll, hl2, hl1']
    have hvb' := (SVal.is_pushAll ns1 (by rw [hl2]; exact okb)).mpr hvb
    -- the second operand as an integer
    obtain ⟨ns2, hl2', hw2, hib⟩ := intArg_sound hl3 (okb.mono (by omega)) hvb' hw1
    have hia' := (SVal.is_pushAll ns2 (by rw [hl3]; exact (intArg_ok (oka.mono (by omega))))).mpr hia
    obtain ⟨hc, hP⟩ := hw2
    obtain ⟨v, hv, hsv⟩ := binVal_sound hbv hia' hib hc
    simp only [wrap] at hP
    rw [pushAll_append, pushAll_append, pushAll_append] at hP hsv
    have hs3 := store_more (ms := ns1 ++ ns2) (by rw [hl2]; exact sb) hsb2
    rw [pushAll_append] at hs3
    exact ⟨v, hv, hK (na ++ (nb ++ (ns1 ++ ns2))) (.val v) μ₂
      (by simp [tmps_append, tmps, hla, hlb, hl1', hl2']) hP (SVal.of_val hsv) hs3⟩
  | .nil, Γ, fs, _, _, _, _, hg, ρF, _, μ, _, _, _, _, _, _, _, _, hst, hw, hK => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    simp only [wp]
    exact hK [] _ μ rfl (by rw [pushAll_nil]; exact hw) (SVal.of_val rfl) (by rw [pushAll_nil]; exact hst)
  | .cons a b, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, gb, hgb, ⟨c, sv⟩, hcv, rfl⟩ := hg
    have oka := gen_ok hga hσ
    obtain ⟨hna, hnb⟩ := consVal_not_fn hcv
    simp only [wrap_append] at hw
    simp only [wp]
    have sa := gen_store_ok hga hσ hsb
    refine gen_sound hga hfs hL hn hag hσ hsb hst hw fun na ca μ₁ hla hwa hca hsa => ?_
    obtain ⟨va, rfl, hva⟩ := SVal.of_not_fn hca hna
    have hl1 : (ρF.pushAll na).tmps.length = n + tmps ga.steps := by
      rw [length_pushAll, hn, hla]
    refine gen_sound hgb (hfs.pushAll na) (hL.pushAll na) hl1 (hag.pushAll (by rw [hn]; exact hσ) na)
      (hσ.mono (Nat.le_add_right _ _)) sa hsa hwa
      fun nb cb μ₂ hlb hwb hcb hsb2 => ?_
    obtain ⟨vb, rfl, hvb⟩ := SVal.of_not_fn hcb hnb
    obtain ⟨hc, hP⟩ := hwb
    have hva' := (SVal.is_pushAll nb (by rw [hl1]; exact oka)).mpr hva
    obtain ⟨hl, hsv⟩ := consVal_sound hcv hva' hvb hc
    simp only [wrap] at hP
    rw [pushAll_append] at hP hsv hsb2
    exact ⟨hl, hK (na ++ nb) (.val (.cons va vb)) μ₂ (by simp [tmps_append, tmps, hla, hlb]) hP
      (SVal.of_val hsv) hsb2⟩
  | .listLen a, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, ⟨c, sv⟩, hlv, rfl⟩ := hg
    simp only [wrap_append] at hw
    simp only [wp]
    refine gen_sound hga hfs hL hn hag hσ hsb hst hw fun na ca μ₁ hla hwa hca hsa => ?_
    obtain ⟨ta, _, hta, _, _⟩ := lenVal_some hlv
    obtain ⟨va, rfl, hva⟩ := SVal.of_not_fn hca (by simp [hta])
    obtain ⟨hc, hP⟩ := hwa
    obtain ⟨hl, hsv⟩ := lenVal_sound hlv hva hc
    simp only [wrap] at hP
    exact ⟨hl, hK na (.val (.int va.lengthNat)) μ₁ (by simp [tmps_append, tmps, hla]) hP
      (SVal.of_val hsv) hsa⟩
  | .matchList s a x xs b, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨_, hnd, gs, hgs, v, hv, cl, hcl, ga, hga, gb, hgb, ⟨js, w, s'⟩, hj, rfl⟩ := hg
    simp only [need_eq_some, Bool.and_eq_true, Option.isNone_iff_eq_none] at hnd
    obtain ⟨hfx, hfxs⟩ := hnd
    have oks : v.Below (n + tmps gs.steps) := by
      have h := gen_ok hgs hσ
      rw [asList_some hv] at h
      exact h
    have oka := gen_ok hga (hσ.mono (Nat.le_add_right _ _))
    have hσb : SBelow (n + tmps gs.steps + tmps ga.steps + 2)
        ((xs, .val (.tmp (n + tmps gs.steps + tmps ga.steps + 1))) ::
          (x, .val (.tmp (n + tmps gs.steps + tmps ga.steps))) :: σ) :=
      SBelow.cons (show _ < _ by omega) (SBelow.cons (show _ < _ by omega) (hσ.mono (by omega)))
    have okb := gen_ok hgb hσb
    have hpb : (Formula.veq v .nil).Below (n + tmps gs.steps) := ⟨oks, trivial⟩
    obtain ⟨hta, hea⟩ := joinBranches_not_fn hj
    simp only [wrap_append] at hw
    simp only [wp]
    have ss := gen_store_ok hgs hσ hsb
    have sa := gen_store_ok hga (hσ.mono (Nat.le_add_right _ _)) ss
    have sb := gen_store_ok hgb hσb (ss.mono (by omega))
    refine gen_sound hgs hfs hL hn hag hσ hsb hst hw fun nc cc μ₁ hlc hwc hcc hsc => ?_
    rw [asList_some hv] at hcc
    obtain ⟨vs, rfl, hvs⟩ := hcc
    simp only [SVal.Is] at hvs
    subst hvs
    obtain ⟨hcd, hwc⟩ := hwc
    rw [wrap_append, wrap_append] at hwc
    have hl1 : (ρF.pushAll nc).tmps.length = n + tmps gs.steps := by
      rw [length_pushAll, hn, hlc]
    have hp1 : (Formula.veq v .nil).Below (ρF.pushAll nc).tmps.length := by rw [hl1]; exact hpb
    have hag1 := hag.pushAll (by rw [hn]; exact hσ) nc
    -- after the steps of both branches, `joinBranches` gives the value and the store of the
    -- `match`
    have join : ∀ (ns : List Slot) (r : Value) (μ' : Store),
        ns.length = tmps ga.steps + (2 + tmps gb.steps) →
        (wrap js P).denote ((ρF.pushAll nc).pushAll ns) →
        ((Formula.veq v .nil).denote ((ρF.pushAll nc).pushAll ns) ∧
            ga.val.Is ((ρF.pushAll nc).pushAll ns) r ∧
            ga.store.denote ((ρF.pushAll nc).pushAll ns) = μ' ∨
          ¬ (Formula.veq v .nil).denote ((ρF.pushAll nc).pushAll ns) ∧
            gb.val.Is ((ρF.pushAll nc).pushAll ns) r ∧
            gb.store.denote ((ρF.pushAll nc).pushAll ns) = μ') →
        K (.val r) μ' := by
      intro ns r μ' hl hw3 hab
      have hl3 : ((ρF.pushAll nc).pushAll ns).tmps.length =
          n + tmps gs.steps + tmps ga.steps + 2 + tmps gb.steps := by
        rw [length_pushAll, hl1, hl]
        omega
      rw [← hl3] at hj
      obtain ⟨nj, hlj, hPj, hrj, hsj⟩ := joinBranches_sound hj
        (by rw [hl3]; exact hpb.mono (by omega)) (by rw [hl3]; exact oka.mono (by omega))
        (by rw [hl3]; exact okb) (by rw [hl3]; exact sa.mono (by omega)) (by rw [hl3]; exact sb)
        hab hw3
      rw [pushAll_append, pushAll_append] at hPj hrj hsj
      exact hK (nc ++ (ns ++ nj)) (.val r) μ'
        (by simp [tmps_append, tmps_guard, tmps, guard, hlc, hl, hlj]; omega)
        hPj (SVal.of_val hrj) hsj
    refine ⟨listCond_sound hcl hcd, fun hnil => ?_, fun vh vt hcons => ?_⟩
    · -- the branch `[]`
      have hpd : (Formula.veq v .nil).denote (ρF.pushAll nc) := hnil
      have hwa := wrap_guard_true hp1 hpd hwc
      refine gen_sound hga (hfs.pushAll nc) (hL.pushAll nc) hl1 hag1 (hσ.mono (by omega)) ss hsc hwa
        fun na ca μ₂ hla hwa' hca hsa2 => ?_
      obtain ⟨va, rfl, hva⟩ := SVal.of_not_fn hca hta
      have hl2 : ((ρF.pushAll nc).pushAll na).tmps.length =
          n + tmps gs.steps + tmps ga.steps := by
        rw [length_pushAll, hl1, hla]
      have hnp : ¬ (Formula.not (.veq v .nil)).denote ((ρF.pushAll nc).pushAll na) := fun h =>
        h ((Formula.denote_pushAll na _ hp1).mpr hpd)
      obtain ⟨nb, hlb, hwb⟩ := wrap_guard_false
        (show (Formula.not (.veq v .nil)).Below _ by rw [hl2]; exact hpb.mono (by omega)) hnp hwa'
      have hlb' : nb.length = 2 + tmps gb.steps := by
        rw [hlb, tmps_append]
        rfl
      have hl3 : (((ρF.pushAll nc).pushAll na).pushAll nb).tmps.length =
          n + tmps gs.steps + tmps ga.steps + 2 + tmps gb.steps := by
        rw [length_pushAll, hl2, hlb']
        omega
      rw [pushAll_append] at hwb hl3
      have hs3 := store_more (ms := nb) (by rw [hl2]; exact sa) hsa2
      have hp3 : (Formula.veq v .nil).denote ((ρF.pushAll nc).pushAll (na ++ nb)) :=
        (Formula.denote_pushAll _ _ hp1).mpr hpd
      have hva3 := (SVal.is_pushAll nb (by rw [hl2]; exact oka)).mpr hva
      rw [pushAll_append] at hva3
      exact join (na ++ nb) va μ₂ (by simp [hla, hlb']) hwb (.inl ⟨hp3, hva3, hs3⟩)
    · -- the branch `::`: the head and the tail are the two numbered values
      have hcons' : v.denote (ρF.pushAll nc) = .cons vh vt := hcons
      have hpd : ¬ (Formula.veq v .nil).denote (ρF.pushAll nc) := by
        simp [Formula.denote, VTerm.denote, hcons']
      obtain ⟨na, hla, hwa⟩ := wrap_guard_false hp1 hpd hwc
      have hl2 : ((ρF.pushAll nc).pushAll na).tmps.length =
          n + tmps gs.steps + tmps ga.steps := by
        rw [length_pushAll, hl1, hla]
      have hnp : (Formula.not (.veq v .nil)).denote ((ρF.pushAll nc).pushAll na) := fun h =>
        hpd ((Formula.denote_pushAll na _ hp1).mp h)
      have hwb := wrap_guard_true
        (show (Formula.not (.veq v .nil)).Below _ by rw [hl2]; exact hpb.mono (by omega)) hnp hwa
      rw [wrap_append] at hwb
      have hvb2 : v.Below ((ρF.pushAll nc).pushAll na).tmps.length := by
        rw [hl2]
        exact oks.mono (by omega)
      have hv2 : v.denote ((ρF.pushAll nc).pushAll na) = .cons vh vt := by
        rw [VTerm.denote_pushAll _ na (by rw [hl1]; exact oks)]
        exact hcons'
      have hf := cons_fact hvb2 hv2
      have ⟨eh, et⟩ := vtmp_push2 ((ρF.pushAll nc).pushAll na) vh vt
      rw [hl2] at hf eh et
      have hwb2 := hwb vh trivial vt hf
      dsimp only [Formula.SlotKind.slot] at hwb2
      rw [← Formula.Env.pushV, ← Formula.Env.pushV] at hwb2
      have e3 : (((ρF.pushAll nc).pushAll na).pushV vh).pushV vt =
          ((ρF.pushAll nc).pushAll na).pushAll [vh, vt] := by
        simp [Formula.Env.pushV, pushAll_append]
      rw [e3] at hwb2 eh et
      have hl3 : (((ρF.pushAll nc).pushAll na).pushAll [vh, vt]).tmps.length =
          n + tmps gs.steps + tmps ga.steps + 2 := by
        rw [length_pushAll, hl2]
        rfl
      have hag2 := (hag1.pushAll (by rw [hl1]; exact hσ.mono (by omega)) na).pushAll
        (by rw [hl2]; exact hσ.mono (by omega)) [vh, vt]
      have hagB := (hag2.cons (x := x) (s := .val (.tmp (n + tmps gs.steps + tmps ga.steps)))
        (v := vh) eh.symm).cons (x := xs)
        (s := .val (.tmp (n + tmps gs.steps + tmps ga.steps + 1))) (v := vt) et.symm
      have hfsB := (((hfs.pushAll nc).pushAll na).pushAll [vh, vt]).cons (v := vh) hfx |>.cons
        (v := vt) hfxs
      have hsc2 := store_pushAll [vh, vt] (by rw [hl2]; exact ss.mono (by omega))
        (store_pushAll na (by rw [hl1]; exact ss) hsc)
      refine gen_sound hgb hfsB (((hL.pushAll nc).pushAll na).pushAll [vh, vt]) hl3 hagB hσb
        (ss.mono (by omega)) hsc2 hwb2 fun nb cb μ₂ hlb hwb' hcb hsb2 => ?_
      obtain ⟨vb, rfl, hvb⟩ := SVal.of_not_fn hcb hea
      rw [pushAll_append, pushAll_append] at hwb' hvb hsb2
      have hp4 : ¬ (Formula.veq v .nil).denote
          ((ρF.pushAll nc).pushAll (na ++ ([.val vh, .val vt] ++ nb))) := fun h =>
        hpd ((Formula.denote_pushAll _ _ hp1).mp h)
      exact join (na ++ ([.val vh, .val vt] ++ nb)) vb μ₂ (by simp [hla, hlb]; omega) hwb'
        (.inr ⟨hp4, hvb, hsb2⟩)
  | .letin x a b, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen] at hg
    split at hg
    case isTrue => cases hg
    case isFalse hx =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
      obtain ⟨ga, hga, hg⟩ := hg
      simp only [wp]
      split at hg
      case h_1 hnever =>
        -- `a` gives no value, so its continuation never runs
        simp only [Option.pure_def, Option.some.injEq] at hg
        subst hg
        refine gen_sound hga hfs hL hn hag hσ hsb hst hw fun _ ca _ _ _ hca _ => ?_
        rw [hnever] at hca
        obtain ⟨_, _, hf⟩ := hca
        exact hf.elim
      simp only [Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hg
      obtain ⟨⟨hxs, sx⟩, hnv, gb, hgb, rfl⟩ := hg
      have hx' : fs.lookup x = none := Option.not_isSome_iff_eq_none.mp hx
      have oka := gen_ok hga hσ
      have hxb := nameVal_ok hnv oka
      simp only [wrap_append] at hw
      have sa := gen_store_ok hga hσ hsb
      refine gen_sound hga hfs hL hn hag hσ hsb hst hw fun na ca μ₁ hla hwa hca hsa => ?_
      obtain ⟨va, rfl, hva⟩ := SVal.of_not_fn hca (nameVal_not_fn hnv)
      have hl1 : (ρF.pushAll na).tmps.length = n + tmps ga.steps := by
        rw [length_pushAll, hn, hla]
      rw [← hl1] at hnv
      obtain ⟨nx, hlx, hwx, hsx⟩ := nameVal_sound hnv (by rw [hl1]; exact oka) hva hwa
      have hl2 : ((ρF.pushAll na).pushAll nx).tmps.length = n + tmps ga.steps + tmps hxs := by
        rw [length_pushAll, hl1, hlx]
      have hag' : Agree σ ρ ((ρF.pushAll na).pushAll nx) := by
        rw [pushAll_append]
        exact hag.pushAll (by rw [hn]; exact hσ) _
      refine gen_sound hgb (((hfs.pushAll na).pushAll nx).cons hx') ((hL.pushAll na).pushAll nx)
        hl2 (hag'.cons hsx) (SBelow.cons hxb (hσ.mono (by omega))) (sa.mono (by omega))
        (store_pushAll nx (by rw [hl1]; exact sa) hsa) hwx
        fun nb cb μ₂ hlb hwb hcb hsb2 => ?_
      rw [pushAll_append, pushAll_append] at hwb hcb hsb2
      exact hK (na ++ (nx ++ nb)) cb μ₂
        (by simp [tmps_append, hla, hlb, hlx]) (by simpa using hwb)
        (by simpa using hcb) hsb2
  | .ite c t e, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gc, hgc, p, hp, gt, hgt, ge, hge, ⟨js, sv, sj⟩, hj, rfl⟩ := hg
    have hcv := asBool_some hp
    have okc := gen_ok hgc hσ
    have okt := gen_ok hgt (hσ.mono (by omega))
    have oke := gen_ok hge (hσ.mono (by omega))
    have hpb : p.Below (n + tmps gc.steps) := by
      rw [hcv] at okc
      exact okc
    simp only [wrap_append] at hw
    simp only [wp]
    have sc := gen_store_ok hgc hσ hsb
    have stt := gen_store_ok hgt (hσ.mono (by omega)) sc
    have ste := gen_store_ok hge (hσ.mono (by omega)) (sc.mono (by omega))
    obtain ⟨hta, hea⟩ := joinBranches_not_fn hj
    refine gen_sound hgc hfs hL hn hag hσ hsb hst hw fun nc cc μ₁ hlc hwc hcc hsc => ?_
    rw [hcv] at hcc
    obtain ⟨_, rfl, b, rfl, hb⟩ := hcc
    have hl1 : (ρF.pushAll nc).tmps.length = n + tmps gc.steps := by
      rw [length_pushAll, hn, hlc]
    have hp1 : p.Below (ρF.pushAll nc).tmps.length := by rw [hl1]; exact hpb
    have hag1 := hag.pushAll (by rw [hn]; exact hσ) nc
    -- after the steps of both branches, `joinBranches` gives the value and the store of the `if`
    have join : ∀ (ns : List Slot) (v : Value) (μ' : Store),
        ns.length = tmps gt.steps + tmps ge.steps →
        (wrap js P).denote ((ρF.pushAll nc).pushAll ns) →
        (p.denote ((ρF.pushAll nc).pushAll ns) ∧ gt.val.Is ((ρF.pushAll nc).pushAll ns) v ∧
            gt.store.denote ((ρF.pushAll nc).pushAll ns) = μ' ∨
          ¬ p.denote ((ρF.pushAll nc).pushAll ns) ∧ ge.val.Is ((ρF.pushAll nc).pushAll ns) v ∧
            ge.store.denote ((ρF.pushAll nc).pushAll ns) = μ') →
        K (.val v) μ' := by
      intro ns v μ' hl hw3 hab
      have hl3 : ((ρF.pushAll nc).pushAll ns).tmps.length =
          n + tmps gc.steps + tmps gt.steps + tmps ge.steps := by
        rw [length_pushAll, hl1, hl]
        omega
      rw [← hl3] at hj
      obtain ⟨nj, hlj, hPj, hvj, hsj⟩ := joinBranches_sound hj
        (by rw [hl3]; exact hpb.mono (by omega)) (by rw [hl3]; exact okt.mono (by omega))
        (by rw [hl3]; exact oke) (by rw [hl3]; exact stt.mono (by omega)) (by rw [hl3]; exact ste)
        hab hw3
      rw [pushAll_append, pushAll_append] at hPj hvj hsj
      exact hK (nc ++ (ns ++ nj)) (.val v) μ'
        (by simp [tmps_append, tmps_guard, hlc, hl, hlj]; omega) hPj (SVal.of_val hvj) hsj
    refine ⟨rfl, fun hbt => ?_, fun hbf => ?_⟩
    · obtain rfl : b = true := by cases hbt; rfl
      have hpd : p.denote (ρF.pushAll nc) := hb.mp rfl
      have hwt := wrap_guard_true hp1 hpd hwc
      refine gen_sound hgt (hfs.pushAll nc) (hL.pushAll nc) hl1 hag1 (hσ.mono (by omega)) sc hsc hwt
        fun nt ct μ₂ hlt hwt' hct hst2 => ?_
      obtain ⟨vt, rfl, hvt⟩ := SVal.of_not_fn hct hta
      have hl2 : ((ρF.pushAll nc).pushAll nt).tmps.length =
          n + tmps gc.steps + tmps gt.steps := by
        rw [length_pushAll, hl1, hlt]
      have hnp : ¬ (Formula.not p).denote ((ρF.pushAll nc).pushAll nt) := fun h =>
        h ((Formula.denote_pushAll nt _ hp1).mpr hpd)
      -- the steps of the other branch don't run
      obtain ⟨ne, hle, hwe⟩ := wrap_guard_false
        (show (Formula.not p).Below _ by rw [hl2]; exact hpb.mono (by omega)) hnp hwt'
      have hs3 := store_more (ms := ne) (by rw [hl2]; exact stt) hst2
      have hvt3 := (SVal.is_pushAll ne (by rw [hl2]; exact okt)).mpr hvt
      rw [pushAll_append] at hwe hvt3
      refine join (nt ++ ne) vt μ₂ (by simp [hlt, hle]) hwe (.inl ⟨?_, hvt3, hs3⟩)
      exact (Formula.denote_pushAll _ _ hp1).mpr hpd
    · obtain rfl : b = false := by cases hbf; rfl
      have hpd : ¬ p.denote (ρF.pushAll nc) := fun h => by simpa using hb.mpr h
      -- the steps of the other branch don't run
      obtain ⟨nt, hlt, hwt⟩ := wrap_guard_false hp1 hpd hwc
      have hl2 : ((ρF.pushAll nc).pushAll nt).tmps.length =
          n + tmps gc.steps + tmps gt.steps := by
        rw [length_pushAll, hl1, hlt]
      have hnp : (Formula.not p).denote ((ρF.pushAll nc).pushAll nt) := fun h =>
        hpd ((Formula.denote_pushAll nt _ hp1).mp h)
      have hwe := wrap_guard_true
        (show (Formula.not p).Below _ by rw [hl2]; exact hpb.mono (by omega)) hnp hwt
      refine gen_sound hge ((hfs.pushAll nc).pushAll nt) ((hL.pushAll nc).pushAll nt) hl2
        (hag1.pushAll (by rw [hl1]; exact hσ.mono (by omega)) nt)
        (hσ.mono (by omega)) (sc.mono (by omega))
        (store_pushAll nt (by rw [hl1]; exact sc) hsc) hwe fun ne ce μ₂ hle hwe' hce hse2 => ?_
      obtain ⟨ve, rfl, hve⟩ := SVal.of_not_fn hce hea
      rw [pushAll_append] at hwe' hve hse2
      refine join (nt ++ ne) ve μ₂ (by simp [hlt, hle]) hwe' (.inr ⟨?_, hve, hse2⟩)
      exact fun h => hpd ((Formula.denote_pushAll _ _ hp1).mp h)
  | .assert c, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gc, hgc, p, hp, rfl⟩ := hg
    simp only [wrap_append] at hw
    simp only [wp]
    refine gen_sound hgc hfs hL hn hag hσ hsb hst hw fun nc cc μ₁ hlc hwc hcc hsc => ?_
    obtain ⟨v, rfl, hv⟩ := SVal.of_not_fn hcc (asCond_not_fn hp)
    obtain ⟨hpd, hP⟩ := hwc
    have hpv := (asCond_is hp hv).mp hpd
    exact ⟨hpv, hK nc (.val .unit) μ₁ (by simp [tmps_append, tmps, hlc]) hP
      (SVal.of_val (assertVal_is hpd)) hsc⟩
  | .app f a, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨gf, hgf, ga, hga, hg⟩ := hg
    have okf := gen_ok hgf hσ
    have oka := gen_ok hga (hσ.mono (Nat.le_add_right _ _))
    split at hg
    case h_1 y c ts t hf ha =>
      -- the precondition on the store before the call,
      -- then the result and the store after, with the postcondition
      simp only [Option.some.injEq] at hg
      subst hg
      rw [hf] at okf
      have okt := asArg_below ha oka
      simp only [wrap_append] at hw
      simp only [wp]
      have sf := gen_store_ok hgf hσ hsb
      have sa := gen_store_ok hga (hσ.mono (Nat.le_add_right _ _)) sf
      refine gen_sound hgf hfs hL hn hag hσ hsb hst hw fun nf cf μ₁ hlf hwf hcf hsf => ?_
      rw [hf] at hcf
      obtain ⟨g', hi, hfn, hleft, hargs, hob, hlink⟩ := hcf
      have hl1 : (ρF.pushAll nf).tmps.length = n + tmps gf.steps := by
        rw [length_pushAll, hn, hlf]
      refine gen_sound hga (hfs.pushAll nf) (hL.pushAll nf) hl1
        (hag.pushAll (by rw [hn]; exact hσ) nf) (hσ.mono (Nat.le_add_right _ _)) sf hsf hwf
        fun na ca μ₂ hla hwa hca hsa => ?_
      obtain ⟨va, rfl, hva⟩ := SVal.of_not_fn hca (asArg_not_fn ha)
      obtain rfl := asArg_is ha hva
      have hl2 : ((ρF.pushAll nf).pushAll na).tmps.length =
          n + tmps gf.steps + tmps ga.steps := by
        rw [length_pushAll, hl1, hla]
      -- the contract of the function, on the stores
      rw [← Callable.link_pushAll na hob] at hlink
      simp only [Callable.Link] at hlink
      obtain ⟨⟨lpre, lpost⟩, hgives⟩ := hlink
      -- the arguments
      have hts := map_vdenote_pushAll na (ρ := ρF.pushAll nf) (by rw [hl1]; exact okf)
      have hvals : calleeArgs cf ++ [t.denote ((ρF.pushAll nf).pushAll na)] =
          (ts ++ [t]).map (·.denote ((ρF.pushAll nf).pushAll na)) := by
        rw [hargs, List.map_append, hts]
        rfl
      -- the store before the call
      have hμ₂ : ga.store.denote ((ρF.pushAll nf).pushAll na) = μ₂ := by
        exact hsa
      obtain ⟨hpre, hpost⟩ := hwa
      have hpre' : (c.contract y ((ρF.pushAll nf).pushAll na)).pre
          ((ts ++ [t]).map (·.denote ((ρF.pushAll nf).pushAll na))) μ₂ := by
        simpa only [Callable.contract, FunSpec.after, specOf, Formula.denote, hμ₂,
          List.append_assoc, List.map_append] using hpre
      simp only [Callee.value]
      refine step_last hfn hleft (by rw [hvals]; exact lpre _ μ₂ hpre') fun v μ' hv => ?_
      rw [hvals] at hv
      have hq := lpost _ μ₂ v μ' hpre' hv
      -- the result `v` is the numbered entry `m`, and the store after is the numbered store
      -- `m + 1`
      have hfit := hgives.fits hv
      have hP1 := SlotKind.hyp_sound hfit hpost
      have e3 : (((ρF.pushAll nf).pushAll na).pushAll [.val v]).pushS μ' =
          ((ρF.pushAll nf).pushAll na).pushAll [.val v, .store μ'] := by
        simp [Formula.Env.pushS, Formula.Env.pushAll, List.append_assoc]
      have hs3 := stmp_pushS (((ρF.pushAll nf).pushAll na).pushAll [.val v]) μ'
      simp only [length_pushAll, hl2, List.length_singleton] at hs3
      rw [e3] at hs3
      have hv3 : (c.res.arg (n + tmps gf.steps + tmps ga.steps)).denote
          (((ρF.pushAll nf).pushAll na).pushAll [.val v, .store μ']) = v := by
        rw [← hl2]
        exact SlotKind.arg_denote [.store μ'] hfit
      have his : (c.res.sval (n + tmps gf.steps + tmps ga.steps)).Is
          (((ρF.pushAll nf).pushAll na).pushAll [.val v, .store μ']) v := by
        rw [← hl2]
        exact SlotKind.sval_is [.store μ'] hfit
      have hbelow : ∀ u ∈ ts ++ [t], u.Below ((ρF.pushAll nf).pushAll na).tmps.length := by
        rw [hl2]
        intro u hu
        simp only [List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact (okf u hu).mono (by omega)
        · exact okt
      have hts3 := map_vdenote_pushAll [.val v, .store μ'] hbelow
      have hs3' : ga.store.denote (((ρF.pushAll nf).pushAll na).pushAll [.val v, .store μ']) = μ₂ := by
        rw [STerm.denote_pushAll _ _ (by rw [hl2]; exact sa), hμ₂]
      have hob2 : ∀ u ∈ c.outer, u.Below ((ρF.pushAll nf).pushAll na).tmps.length :=
        fun u hu => VTerm.Below.mono (by rw [length_pushAll]; omega) (hob u hu)
      have hA : (Formula.postOf y (c.outer ++ ts ++ [t]) ga.store
          (c.res.arg (n + tmps gf.steps + tmps ga.steps))
          (.tmp (n + tmps gf.steps + tmps ga.steps + 1))).denote
            ((((ρF.pushAll nf).pushAll na).pushAll [.val v]).pushS μ') := by
        rw [e3]
        show Formula.Env.postOf _ _ (List.map _ _) _ _ _
        rw [List.append_assoc, List.map_append, hts3, map_vdenote_pushAll _ hob2,
          hs3', hs3, hv3]
        exact hq
      have hP := hP1 μ' hA
      dsimp only [Formula.SlotKind.slot] at hP
      rw [← Formula.Env.pushS] at hP
      rw [e3, pushAll_append, pushAll_append] at hP
      rw [pushAll_append, pushAll_append] at hs3 his
      simp only [wrap] at hP
      exact hK (nf ++ (na ++ [.val v, Slot.store μ'])) _ μ'
        (by simp [tmps_append, tmps, hlf, hla]) hP (SVal.of_val his) hs3
    case h_2 i c ts k t hf ha =>
      -- an argument before the last one: the function waits for the next one
      simp only [Option.some.injEq] at hg
      subst hg
      rw [hf] at okf
      simp only [wrap_append] at hw
      simp only [wp]
      have sf := gen_store_ok hgf hσ hsb
      refine gen_sound hgf hfs hL hn hag hσ hsb hst hw fun nf cf μ₁ hlf hwf hcf hsf => ?_
      rw [hf] at hcf
      obtain ⟨g', hi, hfn, hleft, hargs, hob, hlink⟩ := hcf
      have hl1 : (ρF.pushAll nf).tmps.length = n + tmps gf.steps := by
        rw [length_pushAll, hn, hlf]
      refine gen_sound hga (hfs.pushAll nf) (hL.pushAll nf) hl1 (hag.pushAll (by rw [hn]; exact hσ) nf)
        (hσ.mono (Nat.le_add_right _ _)) sf hsf hwf
        fun na ca μ₂ hla hwa hca hsa => ?_
      obtain ⟨va, rfl, hva⟩ := SVal.of_not_fn hca (asArg_not_fn ha)
      obtain rfl := asArg_is ha hva
      simp only [Callee.value]
      refine step_next hfn hleft fun c' hfn' hleft' hargs' => ?_
      rw [pushAll_append] at hwa hsa
      have hob' : ∀ u ∈ c.outer, u.Below (ρF.pushAll (nf ++ na)).tmps.length := by
        intro u hu
        rw [← pushAll_append, length_pushAll]
        exact (hob u hu).mono (Nat.le_add_right _ _)
      rw [← Callable.link_pushAll na hob, pushAll_append] at hlink
      refine hK (nf ++ na) c' μ₂ (by simp [tmps_append, hlf, hla]) hwa
        ⟨g', hi, hfn', hleft', ?_, hob', hlink⟩ hsa
      have hts := map_vdenote_pushAll na (ρ := ρF.pushAll nf) (by rw [hl1]; exact okf)
      rw [hargs', hargs, ← hts, ← pushAll_append, List.map_append]
      rfl
    case h_3 => cases hg
  | .letrec f x b e₂, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    obtain ⟨l, os, gb, ge, hj, hos, hff, hσf, hxs, hkl, hgb, hge, hnf, rfl⟩ := gen_letrec hg
    have hσ0 : SBelow ρF.tmps.length σ := by rw [hn]; exact hσ
    obtain ⟨hlk, hob⟩ := outerVals_ok hag hσ0 hos
    obtain ⟨c, hc, hlink⟩ := hL f l hj
    have hBL := hlink ρ _ hlk
    simp only [wrap] at hw
    obtain ⟨hbody, hw2⟩ := hw
    rw [wp]
    refine ⟨c, hc, ?_⟩
    intro G
    obtain ⟨ys, ks, res⟩ := l
    simp only [LocalFn.bodyCheck] at hbody
    -- `f` can be called in `e₂` and in its body, with its contract on the stores
    have hfs' : FunsOk ((f, .clos [(f, x, b)] x b ρ) :: ρ) ρF (G :: Γ)
        ((f, some ⟨(x :: (splitLams b).1).length, os, res⟩) :: fs) := by
      have hclos : G.clos = .clos [(f, x, b)] x b ρ := by
        simp [G, RecFun.clos, lams_splitLams]
      rw [← hclos]
      exact hfs.cons_fun hff rfl rfl hob ⟨hBL.1.1, hBL.2⟩
    have hag' : Agree σ ((f, .clos [(f, x, b)] x b ρ) :: ρ) ρF := hag.cons_none hσf
    refine ⟨?_, gen_sound hge hfs' hL hn hag' hσ hsb hst hw2 fun ns c' μ' hl hp hof hs =>
      hK ns c' μ' (by simpa [tmps] using hl) hp (hof.of_not_isFn hnf) hs⟩
    -- the body, for all the stores and the arguments
    intro va
    show wpBody S (G :: Γ) (c ρ) [va] (callEnv [(f, x, b)] x ρ va) b
    refine wpBody_of_all b [va] _ fun ws hws μ₁ hpre => ?_
    obtain ⟨hkh, hP⟩ := hBL.1.2.1 _ μ₁ hpre
    have hk : ([va] ++ ws).length = (x :: (splitLams b).1).length := by
      rw [hkh.length, hkl]
    -- the store is the numbered store `n`, and the arguments come after it
    have hn1 : (ρF.pushS μ₁).tmps.length = n + 1 := by rw [length_pushS, hn]
    have hb1 := hbody μ₁ trivial
    dsimp only [Formula.SlotKind.slot] at hb1
    rw [← Formula.Env.pushS] at hb1
    have hin := forallParams_denote hb1 _ hkh
    have hob1 : ∀ t ∈ os, t.Below (ρF.pushS μ₁).tmps.length :=
      fun t ht => VTerm.Below.mono (by rw [hn1, ← hn]; omega) (hob t ht)
    have hargs : (os ++ paramArgs (n + 1) ks).map
        (·.denote ((ρF.pushS μ₁).pushAll (([va] ++ ws).map .val))) =
        os.map (·.denote ρF) ++ ([va] ++ ws) := by
      rw [List.map_append, paramArgs_denote hn1 hkh, map_vdenote_pushAll _ hob1]
      exact congrArg (· ++ _) (map_vdenote_pushAll [Slot.store μ₁] hob)
    have hstore1 : (STerm.tmp n).denote ((ρF.pushS μ₁).pushAll (([va] ++ ws).map .val)) = μ₁ := by
      rw [STerm.denote_pushAll _ _ (by show n < (ρF.pushS μ₁).tmps.length; omega)]
      have h1 := stmp_pushS ρF μ₁
      rw [hn] at h1
      exact h1
    have hw' := hin (by
      show Formula.Env.pre _ _ (List.map _ _) _
      rw [hargs, hstore1]
      exact hP)
    have hsz := sizeOf_splitLams b
    show wp S (G :: Γ) (splitLams b).2
      (fun c' μ' => (c ρ).post ([va] ++ ws) μ₁ c'.value μ')
      (bindVals (x :: (splitLams b).1) ([va] ++ ws) ((f, .clos [(f, x, b)] x b ρ) :: ρ)) μ₁
    have hzs : ∀ z ∈ x :: (splitLams b).1,
        ((f, some ⟨(x :: (splitLams b).1).length, os, res⟩) :: fs).lookup z =
          none := by
      intro z hz
      obtain ⟨hzf, hzn⟩ := hxs z hz
      have hzf' : (z == f) = false := by simpa using hzf
      simp [List.lookup, hzf', hzn]
    have hlen : ((ρF.pushS μ₁).pushAll (([va] ++ ws).map .val)).tmps.length =
        n + 1 + (x :: (splitLams b).1).length := by
      rw [length_pushAll, hn1, List.length_map, hk]
    have hσ1 : SBelow (ρF.pushS μ₁).tmps.length σ := hσ0.mono (by rw [hn1, ← hn]; omega)
    have hagB := agree_bind (R := (ρF.pushS μ₁).pushAll (([va] ++ ws).map .val))
      (x :: (splitLams b).1) ks ([va] ++ ws) σ ((f, .clos [(f, x, b)] x b ρ) :: ρ) (n + 1)
      hk.symm (paramArgs_denote hn1 hkh) ((hag'.pushAll hσ0 [.store μ₁]).pushAll hσ1 _)
    have hσB := sbelow_bind (x :: (splitLams b).1) ks σ (n + 1) (hσ.mono (by omega))
      (Nat.le_refl _)
    have hsB : (STerm.tmp n).Below (n + 1 + (x :: (splitLams b).1).length) := by
      show n < n + 1 + (x :: (splitLams b).1).length
      omega
    refine gen_sound (ρF := (ρF.pushS μ₁).pushAll (([va] ++ ws).map .val)) hgb
      (funsOk_bind _ _ _ hzs ((hfs'.pushAll [.store μ₁]).pushAll _))
      ((hL.pushAll _).pushAll _) hlen hagB hσB hsB hstore1 hw' fun nb c' μ' _ hp hof hs' => ?_
    -- the result and the store at the end: the postcondition holds on them
    generalize gb.store = s' at hp hs'
    obtain ⟨v, rfl, hv⟩ := SVal.of_not_fn hof (stResPost_not_fn hp)
    have hb : ∀ u ∈ os ++ paramArgs (n + 1) ks,
        u.Below ((ρF.pushS μ₁).pushAll (([va] ++ ws).map .val)).tmps.length := by
      rw [hlen, ← hkl]
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · rw [hn] at hob
        exact VTerm.Below.mono (by omega) (hob u hu)
      · exact paramArgs_below u hu
    have hsb1 : (STerm.tmp n).Below
        ((ρF.pushS μ₁).pushAll (([va] ++ ws).map .val)).tmps.length := by
      show n < _
      rw [hlen]
      omega
    have hq : ρF.postOf f (os.map (·.denote ρF) ++ ([va] ++ ws)) μ₁ v μ' := by
      have h2 := stResPost_sound hp hv
      change Formula.Env.postOf _ _ (List.map _ _) _ _ _ at h2
      rw [map_vdenote_pushAll nb hb, hargs, STerm.denote_pushAll _ nb hsb1, hstore1,
        hs'] at h2
      exact h2
    exact hBL.1.2.2 ([va] ++ ws) μ₁ v μ' hP hq
  | .ref _ e, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ge, hge, t, ht, rfl⟩ := hg
    have se := gen_store_ok hge hσ hsb
    simp only [wrap_append] at hw
    simp only [wp]
    refine gen_sound hge hfs hL hn hag hσ hsb hst hw fun ne ce μ₁ hle hwe hce hse => ?_
    obtain ⟨ve, rfl, hve⟩ := SVal.of_not_fn hce (asArg_not_fn ht)
    obtain rfl := asArg_is ht hve
    have hl1 : (ρF.pushAll ne).tmps.length = n + tmps ge.steps := by
      rw [length_pushAll, hn, hle]
    obtain ⟨w, hok, hP, hv, -, hs2⟩ :=
      opSteps_val (o := .ref t) hl1 se (asArg_below ht (gen_ok hge hσ)) hse hwe
    -- `ref` gives the cell after those of `μ₁`
    obtain rfl : Value.ref μ₁.length = w := Outcome.ok.inj hok
    simp only [pushAll_append] at hP hv hs2
    exact hK _ (.val _) _ (by simp [tmps_append, tmps, opSteps, hle]) hP (SVal.of_val hv) hs2
  | .deref r, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gr, hgr, t, ht, rfl⟩ := hg
    have sr := gen_store_ok hgr hσ hsb
    simp only [wrap_append] at hw
    simp only [wp]
    refine gen_sound hgr hfs hL hn hag hσ hsb hst hw fun nr cr μ₁ hlr hwr hcr hsr => ?_
    rw [asList_some ht] at hcr
    obtain ⟨vr, rfl, hvr⟩ := hcr
    simp only [SVal.Is] at hvr
    subst hvr
    have hl1 : (ρF.pushAll nr).tmps.length = n + tmps gr.steps := by
      rw [length_pushAll, hn, hlr]
    obtain ⟨w, hok, hP, hv, hs1, -⟩ :=
      opSteps_val (o := .deref t) hl1 sr (asList_below ht (gen_ok hgr hσ)) hsr hwr
    refine ⟨w, hok, ?_⟩
    simp only [pushAll_append] at hP hv hs1
    exact hK _ (.val w) μ₁ (by simp [tmps_append, tmps, opSteps, hlr]) hP (SVal.of_val hv) hs1
  | .assign r e, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gr, hgr, ge, hge, t, ht, u, hu, rfl⟩ := hg
    have okr := gen_ok hgr hσ
    have sr := gen_store_ok hgr hσ hsb
    simp only [wrap_append] at hw
    simp only [wp]
    refine gen_sound hgr hfs hL hn hag hσ hsb hst hw fun nr cr μ₁ hlr hwr hcr hsr => ?_
    rw [asList_some ht] at hcr
    obtain ⟨vr, rfl, hvr⟩ := hcr
    simp only [SVal.Is] at hvr
    subst hvr
    have hl1 : (ρF.pushAll nr).tmps.length = n + tmps gr.steps := by
      rw [length_pushAll, hn, hlr]
    refine gen_sound hge (hfs.pushAll nr) (hL.pushAll nr) hl1 (hag.pushAll (by rw [hn]; exact hσ) nr)
      (hσ.mono (Nat.le_add_right _ _)) sr hsr hwr fun ne ce μ₂ hle hwe hce hse => ?_
    obtain ⟨ve, rfl, hve⟩ := SVal.of_not_fn hce (asArg_not_fn hu)
    obtain rfl := asArg_is hu hve
    -- `r` was read before `e`
    have ea : t.denote ((ρF.pushAll nr).pushAll ne) = t.denote (ρF.pushAll nr) :=
      VTerm.denote_pushAll _ _ (by rw [hl1]; exact asList_below ht okr)
    obtain ⟨w, hok, hP, hs2⟩ := check_ok (o := .assign t u) hse hwe
    simp only [Formula.Op.denote, ea] at hok hs2
    refine ⟨w, hok, ?_⟩
    obtain rfl := assignV_unit hok
    simp only [pushAll_append] at hP hs2 ⊢
    exact hK _ (.val .unit) _ (by simp [tmps_append, tmps, hlr, hle]) hP (SVal.of_val rfl) hs2
  | .alloc _ k e, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gk, hgk, ge, hge, tk, htk, te, hte, rfl⟩ := hg
    have okk := gen_ok hgk hσ
    have oke := gen_ok hge (hσ.mono (Nat.le_add_right _ _))
    have sk := gen_store_ok hgk hσ hsb
    have se := gen_store_ok hge (hσ.mono (Nat.le_add_right _ _)) sk
    simp only [wrap_append] at hw
    simp only [wp]
    refine gen_sound hgk hfs hL hn hag hσ hsb hst hw fun nk ck μ₁ hlk hwk hck hsk => ?_
    obtain ⟨vk, rfl, hvk⟩ := SVal.of_not_fn hck (asArg_not_fn htk)
    obtain rfl := asArg_is htk hvk
    have hl1 : (ρF.pushAll nk).tmps.length = n + tmps gk.steps := by
      rw [length_pushAll, hn, hlk]
    refine gen_sound hge (hfs.pushAll nk) (hL.pushAll nk) hl1 (hag.pushAll (by rw [hn]; exact hσ) nk)
      (hσ.mono (Nat.le_add_right _ _)) sk hsk hwk fun ne ce μ₂ hle hwe hce hse => ?_
    obtain ⟨ve, rfl, hve⟩ := SVal.of_not_fn hce (asArg_not_fn hte)
    obtain rfl := asArg_is hte hve
    have hl2 : ((ρF.pushAll nk).pushAll ne).tmps.length = n + tmps gk.steps + tmps ge.steps := by
      rw [length_pushAll, hl1, hle]
    -- the size was computed before the initial value
    have ek : tk.denote ((ρF.pushAll nk).pushAll ne) = tk.denote (ρF.pushAll nk) :=
      VTerm.denote_pushAll _ _ (by rw [hl1]; exact asArg_below htk okk)
    obtain ⟨w, hok, hP, hv, -, hs2⟩ := opSteps_val (o := .alloc tk te) hl2 se
      ⟨(asArg_below htk okk).mono (by omega), asArg_below hte oke⟩ hse hwe
    simp only [Formula.Op.denote, ek] at hok hs2
    refine ⟨w, hok, ?_⟩
    simp only [pushAll_append] at hP hv hs2 ⊢
    exact hK _ (.val w) _ (by simp [tmps_append, tmps, opSteps, hlk, hle]) hP (SVal.of_val hv) hs2
  | .get a i, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, gi, hgi, ta, hta, ti, hti, rfl⟩ := hg
    have oka := gen_ok hga hσ
    have oki := gen_ok hgi (hσ.mono (Nat.le_add_right _ _))
    have sa := gen_store_ok hga hσ hsb
    have si := gen_store_ok hgi (hσ.mono (Nat.le_add_right _ _)) sa
    simp only [wrap_append] at hw
    simp only [wp]
    refine gen_sound hga hfs hL hn hag hσ hsb hst hw fun na ca μ₁ hla hwa hca hsa => ?_
    rw [asList_some hta] at hca
    obtain ⟨va, rfl, hva⟩ := hca
    simp only [SVal.Is] at hva
    subst hva
    have hl1 : (ρF.pushAll na).tmps.length = n + tmps ga.steps := by
      rw [length_pushAll, hn, hla]
    refine gen_sound hgi (hfs.pushAll na) (hL.pushAll na) hl1 (hag.pushAll (by rw [hn]; exact hσ) na)
      (hσ.mono (Nat.le_add_right _ _)) sa hsa hwa fun ni ci μ₂ hli hwi hci hsi => ?_
    obtain ⟨vi, rfl, hvi⟩ := SVal.of_not_fn hci (asArg_not_fn hti)
    obtain rfl := asArg_is hti hvi
    have hl2 : ((ρF.pushAll na).pushAll ni).tmps.length = n + tmps ga.steps + tmps gi.steps := by
      rw [length_pushAll, hl1, hli]
    -- the array was computed before the index
    have ea : ta.denote ((ρF.pushAll na).pushAll ni) = ta.denote (ρF.pushAll na) :=
      VTerm.denote_pushAll _ _ (by rw [hl1]; exact asList_below hta oka)
    obtain ⟨w, hok, hP, hv, hs1, -⟩ := opSteps_val (o := .get ta ti) hl2 si
      ⟨(asList_below hta oka).mono (by omega), asArg_below hti oki⟩ hsi hwi
    simp only [Formula.Op.denote, ea] at hok
    refine ⟨w, hok, ?_⟩
    simp only [pushAll_append] at hP hv hs1
    exact hK _ (.val w) μ₂ (by simp [tmps_append, tmps, opSteps, hla, hli]) hP (SVal.of_val hv) hs1
  | .set a i e, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, gi, hgi, ge, hge, ta, hta, ti, hti, te, hte, rfl⟩ := hg
    have oka := gen_ok hga hσ
    have oki := gen_ok hgi (hσ.mono (Nat.le_add_right _ _))
    have sa := gen_store_ok hga hσ hsb
    have si := gen_store_ok hgi (hσ.mono (Nat.le_add_right _ _)) sa
    simp only [wrap_append] at hw
    simp only [wp]
    refine gen_sound hga hfs hL hn hag hσ hsb hst hw fun na ca μ₁ hla hwa hca hsa => ?_
    rw [asList_some hta] at hca
    obtain ⟨va, rfl, hva⟩ := hca
    simp only [SVal.Is] at hva
    subst hva
    have hl1 : (ρF.pushAll na).tmps.length = n + tmps ga.steps := by
      rw [length_pushAll, hn, hla]
    have hag1 := hag.pushAll (by rw [hn]; exact hσ) na
    refine gen_sound hgi (hfs.pushAll na) (hL.pushAll na) hl1 hag1
      (hσ.mono (Nat.le_add_right _ _)) sa hsa hwa fun ni ci μ₂ hli hwi hci hsi => ?_
    obtain ⟨vi, rfl, hvi⟩ := SVal.of_not_fn hci (asArg_not_fn hti)
    obtain rfl := asArg_is hti hvi
    have hl2 : ((ρF.pushAll na).pushAll ni).tmps.length = n + tmps ga.steps + tmps gi.steps := by
      rw [length_pushAll, hl1, hli]
    refine gen_sound hge ((hfs.pushAll na).pushAll ni) ((hL.pushAll na).pushAll ni) hl2
      (hag1.pushAll (by rw [hl1]; exact hσ.mono (by omega)) ni) (hσ.mono (by omega)) si hsi hwi
      fun ne ce μ₃ hle hwe hce hse => ?_
    obtain ⟨ve, rfl, hve⟩ := SVal.of_not_fn hce (asArg_not_fn hte)
    obtain rfl := asArg_is hte hve
    -- the array, then the index, were computed before the new value
    have ea : ta.denote (((ρF.pushAll na).pushAll ni).pushAll ne) = ta.denote (ρF.pushAll na) := by
      rw [VTerm.denote_pushAll _ ne (by rw [hl2]; exact (asList_below hta oka).mono (by omega)),
        VTerm.denote_pushAll _ ni (by rw [hl1]; exact asList_below hta oka)]
    have ei : ti.denote (((ρF.pushAll na).pushAll ni).pushAll ne) =
        ti.denote ((ρF.pushAll na).pushAll ni) :=
      VTerm.denote_pushAll _ _ (by rw [hl2]; exact asArg_below hti oki)
    obtain ⟨w, hok, hP, hs2⟩ := check_ok (o := .set ta ti te) hse hwe
    simp only [Formula.Op.denote, ea, ei] at hok hs2
    refine ⟨w, hok, ?_⟩
    obtain rfl := setV_unit hok
    simp only [pushAll_append] at hP hs2 ⊢
    exact hK _ (.val .unit) _ (by simp [tmps_append, tmps, hla, hli, hle]) hP (SVal.of_val rfl)
      hs2
  | .len a, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, t, ht, rfl⟩ := hg
    have sa := gen_store_ok hga hσ hsb
    simp only [wrap_append] at hw
    simp only [wp]
    refine gen_sound hga hfs hL hn hag hσ hsb hst hw fun na ca μ₁ hla hwa hca hsa => ?_
    rw [asList_some ht] at hca
    obtain ⟨va, rfl, hva⟩ := hca
    simp only [SVal.Is] at hva
    subst hva
    have hl1 : (ρF.pushAll na).tmps.length = n + tmps ga.steps := by
      rw [length_pushAll, hn, hla]
    obtain ⟨w, hok, hP, hv, hs1, -⟩ :=
      opSteps_val (o := .len t) hl1 sa (asList_below ht (gen_ok hga hσ)) hsa hwa
    refine ⟨w, hok, ?_⟩
    simp only [pushAll_append] at hP hv hs1
    exact hK _ (.val w) μ₁ (by simp [tmps_append, tmps, opSteps, hla]) hP (SVal.of_val hv) hs1
  | .ctor c e, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ge, hge, o, ho, rfl⟩ := hg
    have oke := gen_ok hge hσ
    have se := gen_store_ok hge hσ hsb
    simp only [wrap_append] at hw
    simp only [wp]
    refine gen_sound hge hfs hL hn hag hσ hsb hst hw fun ne ce μ₁ hle hwe hce hse => ?_
    obtain ⟨ve, rfl, hve⟩ := SVal.of_not_fn hce (ctorOp_not_fn ho)
    have hl1 : (ρF.pushAll ne).tmps.length = n + tmps ge.steps := by
      rw [length_pushAll, hn, hle]
    -- the value of `C e` is the numbered value after those of `e`
    have ht := vtmp_pushV (ρF.pushAll ne) (.ctor c ve)
    simp only [Formula.Env.pushV] at ht
    rw [hl1] at ht
    simp only [wrap] at hwe
    have hP := hwe (.ctor c ve) (by
      show o.denote ((ρF.pushAll ne).pushAll [Value.ctor c ve]) =
        .ok ((VTerm.tmp (n + tmps ge.steps)).denote ((ρF.pushAll ne).pushAll [Value.ctor c ve]))
      rw [VOp.denote_pushAll _ _ (by rw [hl1]; exact ctorOp_below ho oke), ctorOp_denote ho hve, ht])
    simp only [pushAll_append] at hP ht
    exact hK (ne ++ [Slot.val (Value.ctor c ve)]) (.val (Value.ctor c ve)) μ₁
      (by simp [tmps_append, tmps, hle]) hP
      (SVal.of_val ht.symm) (store_more (by rw [hl1]; exact se) hse)
  | .ctorCase s c x hit miss, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb,
      hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨_, hfx, gs, hgs, v, hv, gh, hgh, gm, hgm, ⟨js, w, s'⟩, hj, rfl⟩ := hg
    simp only [need_eq_some, Option.isNone_iff_eq_none] at hfx
    have oks : v.Below (n + tmps gs.steps) := by
      have h := gen_ok hgs hσ
      rw [asList_some hv] at h
      exact h
    have hσh : SBelow (n + tmps gs.steps + 1) ((x, .val (.tmp (n + tmps gs.steps))) :: σ) :=
      SBelow.cons (show _ < _ by omega) (hσ.mono (by omega))
    have okh := gen_ok hgh hσh
    have okm := gen_ok hgm (hσ.mono (by omega))
    have hpb : (Formula.vok (.payload c v)).Below (n + tmps gs.steps) := oks
    obtain ⟨hta, hea⟩ := joinBranches_not_fn hj
    have ss := gen_store_ok hgs hσ hsb
    have sh := gen_store_ok hgh hσh (ss.mono (by omega))
    have sm := gen_store_ok hgm (hσ.mono (by omega)) (ss.mono (by omega))
    simp only [wrap_append] at hw
    simp only [wp]
    refine gen_sound hgs hfs hL hn hag hσ hsb hst hw fun nc cc μ₁ hlc hwc hcc hsc => ?_
    rw [asList_some hv] at hcc
    obtain ⟨vs, rfl, hvs⟩ := hcc
    simp only [SVal.Is] at hvs
    subst hvs
    obtain ⟨hcd, hwc⟩ := hwc
    rw [wrap_append, wrap_append] at hwc
    have hl1 : (ρF.pushAll nc).tmps.length = n + tmps gs.steps := by
      rw [length_pushAll, hn, hlc]
    have hp1 : (Formula.vok (.payload c v)).Below (ρF.pushAll nc).tmps.length := by
      rw [hl1]
      exact hpb
    have hag1 := hag.pushAll (by rw [hn]; exact hσ) nc
    -- after the steps of both branches, `joinBranches` gives the value and the store of the
    -- `match`
    have join : ∀ (ns : List Slot) (r : Value) (μ' : Store),
        ns.length = 1 + tmps gh.steps + tmps gm.steps →
        (wrap js P).denote ((ρF.pushAll nc).pushAll ns) →
        ((Formula.vok (.payload c v)).denote ((ρF.pushAll nc).pushAll ns) ∧
            gh.val.Is ((ρF.pushAll nc).pushAll ns) r ∧
            gh.store.denote ((ρF.pushAll nc).pushAll ns) = μ' ∨
          ¬ (Formula.vok (.payload c v)).denote ((ρF.pushAll nc).pushAll ns) ∧
            gm.val.Is ((ρF.pushAll nc).pushAll ns) r ∧
            gm.store.denote ((ρF.pushAll nc).pushAll ns) = μ') →
        K (.val r) μ' := by
      intro ns r μ' hl hw3 hab
      have hl3 : ((ρF.pushAll nc).pushAll ns).tmps.length =
          n + tmps gs.steps + 1 + tmps gh.steps + tmps gm.steps := by
        rw [length_pushAll, hl1, hl]
        omega
      rw [← hl3] at hj
      obtain ⟨nj, hlj, hPj, hrj, hsj⟩ := joinBranches_sound hj
        (by rw [hl3]; exact hpb.mono (by omega)) (by rw [hl3]; exact okh.mono (by omega))
        (by rw [hl3]; exact okm) (by rw [hl3]; exact sh.mono (by omega)) (by rw [hl3]; exact sm)
        hab hw3
      rw [pushAll_append, pushAll_append] at hPj hrj hsj
      exact hK (nc ++ (ns ++ nj)) (.val r) μ'
        (by simp [tmps_append, tmps_guard, tmps, guard, hlc, hl, hlj]; omega)
        hPj (SVal.of_val hrj) hsj
    refine ⟨hcd, fun vh hhit => ?_, fun c' vm hmiss hne => ?_⟩
    · -- the branch `C x`: `x` is the numbered value after those of `s`
      have hhit' : v.denote (ρF.pushAll nc) = .ctor c vh := hhit
      have hpd : (Formula.vok (.payload c v)).denote (ρF.pushAll nc) := by
        show (payloadV c (v.denote (ρF.pushAll nc))).isOk = true
        rw [hhit']
        simp [payloadV, Outcome.isOk]
      have hwh := wrap_guard_true hp1 hpd hwc
      rw [wrap_append] at hwh
      have ev : v.denote ((ρF.pushAll nc).pushAll [vh]) = .ctor c vh := by
        rw [VTerm.denote_pushAll _ _ (by rw [hl1]; exact oks), hhit']
      have et := vtmp_pushV (ρF.pushAll nc) vh
      simp only [Formula.Env.pushV] at et
      rw [hl1] at et
      have hwh2 := hwh vh (by
        show payloadV c (v.denote ((ρF.pushAll nc).pushAll [vh])) =
          .ok ((VTerm.tmp _).denote ((ρF.pushAll nc).pushAll [vh]))
        rw [ev, et]
        simp [payloadV])
      have hl3 : ((ρF.pushAll nc).pushAll [vh]).tmps.length = n + tmps gs.steps + 1 := by
        rw [length_pushAll, hl1]
        rfl
      have hagH := (hag1.pushAll (by rw [hl1]; exact hσ.mono (by omega)) [vh]).cons (x := x)
        (s := .val (.tmp (n + tmps gs.steps))) (v := vh) et.symm
      have hfsH := ((hfs.pushAll nc).pushAll [vh]).cons (v := vh) hfx
      refine gen_sound hgh hfsH ((hL.pushAll nc).pushAll [vh]) hl3 hagH hσh (ss.mono (by omega))
        (store_pushAll [vh] (by rw [hl1]; exact ss) hsc) hwh2
        fun nh ch μ₂ hlh hwh' hch hsh => ?_
      obtain ⟨vb, rfl, hvb⟩ := SVal.of_not_fn hch hta
      have hl4 : (((ρF.pushAll nc).pushAll [vh]).pushAll nh).tmps.length =
          n + tmps gs.steps + 1 + tmps gh.steps := by
        rw [length_pushAll, hl3, hlh]
      -- the branch `_` is skipped
      have hnp : ¬ (Formula.not (.vok (.payload c v))).denote
          (((ρF.pushAll nc).pushAll [vh]).pushAll nh) := fun h => h (by
        rw [pushAll_append]
        exact (Formula.denote_pushAll _ _ hp1).mpr hpd)
      obtain ⟨nm, hlm, hwm⟩ := wrap_guard_false
        (show (Formula.not (.vok (.payload c v))).Below _ by rw [hl4]; exact hpb.mono (by omega))
        hnp hwh'
      have hs3 := store_pushAll nm (by rw [hl4]; exact sh) hsh
      have hvb' := (SVal.is_pushAll nm (by rw [hl4]; exact okh)).mpr hvb
      rw [pushAll_append, pushAll_append] at hwm hs3 hvb'
      exact join _ vb μ₂ (by simp [hlh, hlm]; omega) hwm
        (.inl ⟨(Formula.denote_pushAll _ _ hp1).mpr hpd, hvb', hs3⟩)
    · -- the branch `_`: `s` is another constructor
      have hmiss' : v.denote (ρF.pushAll nc) = .ctor c' vm := hmiss
      have hpd : ¬ (Formula.vok (.payload c v)).denote (ρF.pushAll nc) := by
        show ¬ (payloadV c (v.denote (ρF.pushAll nc))).isOk = true
        rw [hmiss']
        simp [payloadV, hne, Outcome.isOk]
      obtain ⟨nh, hlh, hwh⟩ := wrap_guard_false hp1 hpd hwc
      have hlh' : nh.length = 1 + tmps gh.steps := by
        rw [hlh, tmps_append]
        rfl
      have hl2 : ((ρF.pushAll nc).pushAll nh).tmps.length = n + tmps gs.steps + 1 + tmps gh.steps := by
        rw [length_pushAll, hl1, hlh']
        omega
      have hnp : (Formula.not (.vok (.payload c v))).denote ((ρF.pushAll nc).pushAll nh) := fun h =>
        hpd ((Formula.denote_pushAll nh _ hp1).mp h)
      have hwm := wrap_guard_true
        (show (Formula.not (.vok (.payload c v))).Below _ by rw [hl2]; exact hpb.mono (by omega))
        hnp hwh
      have hagM := hag1.pushAll (by rw [hl1]; exact hσ.mono (by omega)) nh
      refine gen_sound hgm ((hfs.pushAll nc).pushAll nh) ((hL.pushAll nc).pushAll nh) hl2 hagM
        (hσ.mono (by omega)) (ss.mono (by omega)) (store_pushAll nh (by rw [hl1]; exact ss) hsc)
        hwm fun nm cm μ₂ hlm hwm' hcm hsm => ?_
      obtain ⟨vb, rfl, hvb⟩ := SVal.of_not_fn hcm hea
      rw [pushAll_append] at hwm' hvb hsm
      have hp3 : ¬ (Formula.vok (.payload c v)).denote ((ρF.pushAll nc).pushAll (nh ++ nm)) :=
        fun h => hpd ((Formula.denote_pushAll _ _ hp1).mp h)
      exact join (nh ++ nm) vb μ₂ (by simp [hlh', hlm]) hwm' (.inr ⟨hp3, hvb, hsm⟩)
  -- the fields run as the list `Expr.ofList es`
  | .record es, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gl, hgl, t, ht, rfl⟩ := hg
    rw [genList_eq] at hgl
    have := sizeOf_ofList es
    have sl := gen_store_ok hgl hσ hsb
    simp only [wrap_append] at hw
    simp only [wp]
    rw [← wp_ofList]
    refine gen_sound hgl hfs hL hn hag hσ hsb hst hw fun nl cl μ₁ hll hwl hcl hsl => ?_
    rw [asList_some ht] at hcl
    obtain ⟨vl, rfl, hvl⟩ := hcl
    simp only [SVal.Is] at hvl
    subst hvl
    have hl1 : (ρF.pushAll nl).tmps.length = n + tmps gl.steps := by
      rw [length_pushAll, hn, hll]
    have hb : t.Below (ρF.pushAll nl).tmps.length := by
      rw [hl1]
      exact asList_below ht (gen_ok hgl hσ)
    -- the record is the numbered value after those of the fields
    have hv := vtmp_pushV (ρF.pushAll nl) (.record (t.denote (ρF.pushAll nl)).elems)
    simp only [Formula.Env.pushV] at hv
    rw [hl1] at hv
    simp only [wrap] at hwl
    have hP := hwl (.record (t.denote (ρF.pushAll nl)).elems) (by
      show (Formula.VOp.record t).denote ((ρF.pushAll nl).pushAll _) =
        .ok ((VTerm.tmp (n + tmps gl.steps)).denote ((ρF.pushAll nl).pushAll _))
      rw [VOp.denote_pushAll _ _ (o := .record t) hb, hv]
      rfl)
    simp only [pushAll_append] at hP hv
    exact hK _ (.val _) μ₁ (by simp [tmps_append, tmps, hll]) hP (SVal.of_val hv.symm)
      (store_more (by rw [hl1]; exact sl) hsl)
  | .field e i, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ge, hge, t, ht, rfl⟩ := hg
    have se := gen_store_ok hge hσ hsb
    simp only [wrap_append] at hw
    simp only [wp]
    refine gen_sound hge hfs hL hn hag hσ hsb hst hw fun ne ce μ₁ hle hwe hce hse => ?_
    rw [asList_some ht] at hce
    obtain ⟨ve, rfl, hve⟩ := hce
    simp only [SVal.Is] at hve
    subst hve
    have hl1 : (ρF.pushAll ne).tmps.length = n + tmps ge.steps := by
      rw [length_pushAll, hn, hle]
    obtain ⟨w, hok, hP, hv⟩ :=
      vopSteps_val (o := .field i t) hl1 (asList_below ht (gen_ok hge hσ)) hwe
    refine ⟨w, hok, ?_⟩
    simp only [pushAll_append] at hP hv
    exact hK _ (.val w) μ₁ (by simp [tmps_append, tmps, vopSteps, hle]) hP (SVal.of_val hv)
      (store_more (by rw [hl1]; exact se) hse)
  | .setField e i w, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw,
      hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ge, hge, gw, hgw, t, ht, u, hu, rfl⟩ := hg
    have oke := gen_ok hge hσ
    have okw := gen_ok hgw (hσ.mono (Nat.le_add_right _ _))
    have se := gen_store_ok hge hσ hsb
    have sw := gen_store_ok hgw (hσ.mono (Nat.le_add_right _ _)) se
    simp only [wrap_append] at hw
    simp only [wp]
    refine gen_sound hge hfs hL hn hag hσ hsb hst hw fun ne ce μ₁ hle hwe hce hse => ?_
    rw [asList_some ht] at hce
    obtain ⟨ve, rfl, hve⟩ := hce
    simp only [SVal.Is] at hve
    subst hve
    have hl1 : (ρF.pushAll ne).tmps.length = n + tmps ge.steps := by
      rw [length_pushAll, hn, hle]
    refine gen_sound hgw (hfs.pushAll ne) (hL.pushAll ne) hl1 (hag.pushAll (by rw [hn]; exact hσ) ne)
      (hσ.mono (Nat.le_add_right _ _)) se hse hwe fun nw cw μ₂ hlw hww hcw hsw => ?_
    obtain ⟨vw, rfl, hvw⟩ := SVal.of_not_fn hcw (asArg_not_fn hu)
    obtain rfl := asArg_is hu hvw
    -- `e` was computed before `w`
    have ea : t.denote ((ρF.pushAll ne).pushAll nw) = t.denote (ρF.pushAll ne) :=
      VTerm.denote_pushAll _ _ (by rw [hl1]; exact asList_below ht oke)
    have hl2 : ((ρF.pushAll ne).pushAll nw).tmps.length = n + tmps ge.steps + tmps gw.steps := by
      rw [length_pushAll, hl1, hlw]
    have hob : (Formula.VOp.setField i t u).Below (n + tmps ge.steps + tmps gw.steps) :=
      ⟨(asList_below ht oke).mono (by omega), asArg_below hu okw⟩
    obtain ⟨r, hok, hP, hv⟩ := vopSteps_val hl2 hob hww
    simp only [Formula.VOp.denote, ea] at hok
    refine ⟨r, hok, ?_⟩
    simp only [pushAll_append] at hP hv hsw hl2
    exact hK _ (.val r) μ₂ (by simp [tmps_append, tmps, vopSteps, hle, hlw]) hP (SVal.of_val hv)
      (store_more (by rw [hl2]; exact sw) hsw)
  | .lam .., Γ, fs, _, _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .letand .., Γ, fs, _, _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp [gen] at hg
  -- the step `check ff` doesn't hold, so the run never gets to `raise`
  | .raise _, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    simp [wrap, Formula.denote] at hw
  | .tryw e _ _, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen] at hg
    simp only [wp]
    exact gen_sound hg hfs hL hn hag hσ hsb hst hw hK
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- `vc` is sound: its formula, in `ρF`, gives `wp` of `e` for `K`, if `Q` on the store at the
    end and the result gives `K`. -/
theorem vc_sound {S : Contracts} {locals : List (Var × LocalFn)} {Γ : List RecFun}
    {fs : List (Var × Option Callable)} {σ : List (Var × SVal)} {n : Nat} {e : Expr}
    {Q : STerm → SVal → Formula} {int : Bool} {ρF : Formula.Env} {ρ : Diva.Env}
    {μ : Store} {K : CPost} (h : (vc locals fs σ n e Q int).denote ρF)
    (hfs : FunsOk ρ ρF Γ fs) (hL : LocalsOk S locals ρF) (hn : ρF.tmps.length = n)
    (hσ : Agree σ ρ ρF) (hσb : SBelow n σ) (hμ : ρF.store = μ)
    (hQ : ∀ ns st s c μ', (Q st s).denote (ρF.pushAll ns) → s.Of Γ (ρF.pushAll ns) c →
      st.denote (ρF.pushAll ns) = μ' → K c μ') :
    wp S Γ e K ρ μ := by
  unfold vc at h
  split at h
  case h_1 g hg =>
    rw [wrap_append] at h
    refine gen_sound hg hfs hL hn hσ hσb trivial hμ h fun ns c μ' hl hw hc hs => ?_
    by_cases hnf : ∀ i c' ts k, g.val ≠ .fn i c' ts k
    case neg =>
      -- a function as the result: `intArgIf` keeps it, with no steps
      simp only [Classical.not_forall, Classical.not_not] at hnf
      obtain ⟨i, c', ts, k, hv⟩ := hnf
      rw [hv] at hw hc
      have hf : intArgIf int (n + tmps g.steps) (.fn i c' ts k) = ([], .fn i c' ts k) := by
        cases int <;> rfl
      rw [hf] at hw
      exact hQ ns g.store _ c μ' hw hc hs
    case pos =>
      obtain ⟨v, rfl, hv⟩ := SVal.of_not_fn hc hnf
      have hm : (ρF.pushAll ns).tmps.length = n + tmps g.steps := by
        rw [length_pushAll, hn, hl]
      obtain ⟨ns2, _, hP, hi⟩ := intArgIf_sound hm (gen_ok hg hσb) hv hw
      have hs2 := store_pushAll ns2 (by rw [hm]; exact gen_store_ok hg hσb trivial) hs
      rw [pushAll_append] at hP hi hs2
      exact hQ (ns ++ ns2) g.store _ (.val v) μ' hP (SVal.of_val hi) hs2
  case h_2 => exact h.elim

/-! ## The body of a function on integers and lists -/


/-- The name `p.1` holds a value of the kind `p.2` in `ρ`. A store is read as a value. -/
def holds (ρ : Diva.Env) (p : Var × SlotKind) : Bool :=
  match p.2, ρ.lookup p.1 with
  | .int, some (.int _) => true
  | .bool, some (.bool _) => true
  | .val, some _ => true
  | .store, some _ => true
  | _, _ => false

/-- The value that the name `x` holds in `ρ`, or `()`. -/
def valOf (ρ : Diva.Env) (x : Var) : Value := (ρ.lookup x).getD .unit

/-- The name `p.1` holds the address `p.2` in `ρ`. -/
def holdsRef (ρ : Diva.Env) (p : Var × Nat) : Bool :=
  match ρ.lookup p.1 with
  | some (.ref l) => l == p.2
  | _ => false


/-- The contract of the function `f` in a body: the contract of the first function of `Γ`
    with the name `f`, else the contract of the loop `f` in `lspecs`. -/
def specAt (Γ : List RecFun) (lspecs : List (Var × FunSpec)) (f : Var) : Option FunSpec :=
  match Γ.find? (·.name == f) with
  | some g => some g.spec
  | none => lspecs.lookup f

/-- The formula environment of a body that runs in `ρ` and the store `μ`: the integers
    and values of `ρ`, the store `μ`, the postcondition `spost` on the store at the end, and
    the contracts of the functions of `Γ` and of the loops `lspecs`. -/
def bodyEnv (ρ : Diva.Env) (μ : Store) (spost : Store → List Value → Prop) (Γ : List RecFun)
    (lspecs : List (Var × FunSpec)) : Formula.Env where
  store := μ
  post := spost
  pre f vs μ' := match specAt Γ lspecs f with
    | some s => s.pre vs μ'
    | none => False
  postOf f vs μ' v μ'' := match specAt Γ lspecs f with
    | some s => s.post vs μ' v μ''
    | none => False
  vars := valOf ρ

/-- The contract of `f` in `bodyEnv` is `specAt f`. -/
theorem specOf_bodyEnv {ρ : Diva.Env} {μ : Store} {spost : Store → List Value → Prop}
    {Γ : List RecFun} {lspecs : List (Var × FunSpec)} {f : Var} {s : FunSpec}
    (h : specAt Γ lspecs f = some s) : specOf (bodyEnv ρ μ spost Γ lspecs) f = s := by
  simp only [specOf, bodyEnv, h]

/-- A name that `ps.map (·.1, f ·)` finds is the name of an entry `p` of `ps`, and stands for
    `f p`. -/
theorem lookup_map {α : Type} {f : Var × α → SVal} {x : Var} {s : SVal} :
    ∀ {ps : List (Var × α)}, (ps.map fun p => (p.1, f p)).lookup x = some s →
      ∃ a, (x, a) ∈ ps ∧ s = f (x, a)
  | [], h => by simp at h
  | (y, a) :: ps, h => by
    simp only [List.map_cons, List.lookup] at h
    split at h
    case h_1 hxy =>
      cases h
      have hyx : x = y := beq_iff_eq.mp hxy
      subst hyx
      exact ⟨a, List.mem_cons_self .., rfl⟩
    case h_2 =>
      obtain ⟨a', ha, hs⟩ := lookup_map h
      exact ⟨a', List.mem_cons_of_mem _ ha, hs⟩

/-- A name that `a ++ b` finds is found by `a` or by `b`. -/
theorem lookup_append_some {b : List (Var × SVal)} {x : Var} {s : SVal} :
    ∀ {a : List (Var × SVal)}, (a ++ b).lookup x = some s → a.lookup x = some s ∨ b.lookup x = some s
  | [], h => .inr h
  | (y, v) :: a, h => by
    simp only [List.cons_append, List.lookup] at h ⊢
    split at h
    case h_1 => exact .inl h
    case h_2 => exact lookup_append_some h

/-- A name of `params ps gs` stands for a parameter of `ps` of its kind, or for its address. -/
theorem lookup_params {x : Var} {s : SVal} {ps : List (Var × SlotKind)} {gs : List (Var × Nat)}
    (h : (params ps gs).lookup x = some s) :
    (∃ k, (x, k) ∈ ps ∧ s = k.var x) ∨ (∃ l, (x, l) ∈ gs ∧ s = .val (.ref l)) := by
  rcases lookup_append_some h with h | h
  · exact .inl (lookup_map h)
  · exact .inr (lookup_map h)

theorem agree_params {ρ : Diva.Env} {spost : Store → List Value → Prop} {Γb : List RecFun}
    {lspecs : List (Var × FunSpec)} {ps : List (Var × SlotKind)} {gs : List (Var × Nat)}
    (hp : ps.all (holds ρ) = true) (hg : gs.all (holdsRef ρ) = true) :
    Agree (params ps gs) ρ (bodyEnv ρ μ spost Γb lspecs) := by
  intro x s h
  rcases lookup_params h with ⟨k, hmem, rfl⟩ | ⟨l, hmem, rfl⟩
  · have hk := List.all_eq_true.mp hp (x, k) hmem
    simp only [holds] at hk
    split at hk
    case h_1 n hn =>
      exact ⟨.int n, hn, by simp [SlotKind.var, SVal.Is, Term.denote, bodyEnv, valOf, Formula.toInt, hn]⟩
    case h_2 b hv =>
      refine ⟨.bool b, hv, b, rfl, ?_⟩
      simp [Formula.denote, BTerm.denote, bodyEnv, valOf, Formula.toBool, hv]
    case h_3 v hv =>
      exact ⟨v, hv, by simp [SlotKind.var, SVal.Is, VTerm.denote, bodyEnv, valOf, hv]⟩
    case h_4 v hv =>
      exact ⟨v, hv, by simp [SlotKind.var, SVal.Is, VTerm.denote, bodyEnv, valOf, hv]⟩
    case h_5 => cases hk
  · have href := List.all_eq_true.mp hg (x, l) hmem
    simp only [holdsRef] at href
    split at href
    case h_1 l' hv =>
      have hl' : l' = l := beq_iff_eq.mp href
      subst hl'
      exact ⟨.ref l', hv, by simp [SVal.Is, VTerm.denote]⟩
    case h_2 => cases href

/-- A parameter reads no numbered entry. -/
theorem var_below (k : SlotKind) (x : Var) (n : Nat) : (k.var x).Below n := by
  cases k
  case bool => simp [SlotKind.var, SVal.Below, Formula.Below, BTerm.Below]
  all_goals trivial

theorem sbelow_params (ps : List (Var × SlotKind)) (gs : List (Var × Nat) := []) :
    SBelow 0 (params ps gs) := by
  intro p hp
  simp only [params, List.mem_append, List.mem_map] at hp
  rcases hp with ⟨⟨x, k⟩, _, rfl⟩ | ⟨x, _, rfl⟩
  · exact var_below k x 0
  · trivial

/-- The functions of `Γ`, one for each entry of `fs`: the names are those of `Γ`. A function
    that `fs` says can be called has its number of parameters, its closure in `ρ`, no outer
    names, and results of the kind that `fs` gives. -/
def NamesOk (ρ : Diva.Env) : List RecFun → List (Var × Option Callable) → Prop
  | [], [] => True
  | g :: Γ, (x, o) :: fs => x = g.name ∧
      (match o with
       | some c => c.arity = g.rest.length + 1 ∧ ρ.lookup x = some g.clos ∧ c.outer = [] ∧
           g.spec.Gives c.res
       | none => True) ∧
      NamesOk ρ Γ fs
  | _, _ => False

/-- A name that `fs` doesn't have isn't the name of a function of `Γ`. -/
theorem NamesOk.absent {ρ : Diva.Env} {x : Var} :
    ∀ {Γ : List RecFun} {fs : List (Var × Option Callable)}, NamesOk ρ Γ fs →
      fs.lookup x = none → Γ.find? (·.name == x) = none
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim
  | g :: Γ, (y, o) :: fs, ⟨hy, _, hfs⟩, h => by
    subst hy
    simp only [List.lookup] at h
    split at h
    case h_1 => cases h
    case h_2 hxg =>
      have hgx : (g.name == x) = false := by
        rw [beq_eq_false_iff_ne]
        intro hgx
        rw [hgx, beq_self_eq_true] at hxg
        cases hxg
      simp [List.find?, hgx, NamesOk.absent hfs h]

/-- A function that `fs` says can be called is the first function of `Γ` with its name. -/
theorem NamesOk.found {ρ : Diva.Env} {x : Var} {c : Callable} :
    ∀ {Γ : List RecFun} {fs : List (Var × Option Callable)}, NamesOk ρ Γ fs →
      fs.lookup x = some (some c) → ∃ g, Γ.find? (·.name == x) = some g ∧
        c.arity = g.rest.length + 1 ∧ ρ.lookup x = some g.clos ∧ c.outer = [] ∧
        g.spec.Gives c.res
  | [], [], _, h => by simp at h
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim
  | g :: Γ, (y, o) :: fs, ⟨hy, ho, hfs⟩, h => by
    subst hy
    simp only [List.lookup] at h
    split at h
    case h_1 hxg =>
      cases h
      have hxg' : x = g.name := beq_iff_eq.mp hxg
      subst hxg'
      exact ⟨g, by simp [List.find?], ho⟩
    case h_2 hxg =>
      have hgx : (g.name == x) = false := by
        rw [beq_eq_false_iff_ne]
        intro hgx
        rw [hgx, beq_self_eq_true] at hxg
        cases hxg
      obtain ⟨g', hg', rest⟩ := NamesOk.found hfs h
      exact ⟨g', by simp [List.find?, hgx, hg'], rest⟩

/-- The functions of `Γ`, as `gen` reads them in `bodyEnv`. -/
theorem funsOk_top {ρ : Diva.Env} {spost : Store → List Value → Prop} {Γ : List RecFun}
    {lspecs : List (Var × FunSpec)} {fs : List (Var × Option Callable)}
    (h : NamesOk ρ Γ fs) : FunsOk ρ (bodyEnv ρ μ spost Γ lspecs) Γ fs where
  absent := h.absent
  found {x c} hx := by
    obtain ⟨g, hg, hk, hl, ho, hgr⟩ := h.found hx
    refine ⟨g, hg, hk, hl, by simp [ho], ?_, hgr⟩
    have hs : specAt Γ lspecs x = some g.spec := by simp [specAt, hg]
    simp only [Callable.contract, specOf_bodyEnv hs, ho, List.map_nil]
    exact ⟨fun vs μ₁ h => h, fun vs μ₁ v μ₂ _ h => h⟩

/-- `s` says what the contract `S f` of a loop says, where the names `ys` hold the integers
    `os`: `s` reads `os`, then the arguments, of the kinds `ks`. The loop gives results of the
    kind `k`. -/
def LocalLink (s : FunSpec) (S : Contracts) (f : Var) (ys : List Var)
    (ks : List SlotKind) (k : SlotKind := .val) : Prop :=
  ∃ c, S f = some c ∧ ∀ E os, Lookups E ys os →
    StBodyLink ks (s.after os) (c E) ∧ (c E).Gives k

/-- The first values of `vs`, one for each name of `ys`, as an environment, and the other
    values. -/
def splitEnv : List Var → List Value → Diva.Env × List Value
  | [], vs => ([], vs)
  | _ :: _, [] => ([], [])
  | y :: ys, v :: vs => ((y, v) :: (splitEnv ys vs).1, (splitEnv ys vs).2)

theorem splitEnv_append {vs : List Value} :
    ∀ {ys : List Var} {os : List Value}, os.length = ys.length →
      splitEnv ys (os ++ vs) = (ys.zip os, vs)
  | [], [], _ => rfl
  | y :: ys, o :: os, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [splitEnv, splitEnv_append h]

/-- The contract of the loop `f` in `S`. The contract reads the names `ys` outside the loop:
    their values are the first arguments. -/
def ofContract (S : Contracts) (f : Var) (ys : List Var) : FunSpec where
  pre vs μ := match S f with
    | some c => (c (splitEnv ys vs).1).pre (splitEnv ys vs).2 μ
    | none => False
  post vs μ v μ' := match S f with
    | some c => (c (splitEnv ys vs).1).post (splitEnv ys vs).2 μ v μ'
    | none => False

/-- `ofContract` says what the contract `c` of `f` says, if `c` reads its environment only at
    the names `ys`, its precondition gives arguments of the kinds `ks`, and its postcondition
    results of the kind `k`. -/
theorem ofContract_link {S : Contracts} {f : Var} {c : Diva.Env → FunSpec}
    {ys : List Var} {ks : List SlotKind} {k : SlotKind} (hc : S f = some c)
    (henv : ∀ E os, Lookups E ys os → c E = c (ys.zip os))
    (hk : ∀ E vs μ, (c E).pre vs μ → KindsHold ks vs) (hg : ∀ E, (c E).Gives k) :
    LocalLink (ofContract S f ys) S f ys ks k := by
  refine ⟨c, hc, fun E os hl => ?_⟩
  have hs : ∀ vs, splitEnv ys (os ++ vs) = (ys.zip os, vs) :=
    fun _ => splitEnv_append (Lookups.length hl)
  simp only [ofContract, FunSpec.after, hc, hs, ← henv E os hl]
  exact ⟨⟨⟨fun vs μ h => h, fun vs μ v μ' _ h => h⟩, fun vs μ h => ⟨hk E vs μ h, h⟩,
    fun vs μ v μ' _ h => h⟩, hg E⟩

/-- Each loop `f` of `locals`, `l`, isn't a function of `fs`, and has a contract in
    `lspecs`, with its `LocalLink`. -/
def LocalSpecsOk (S : Contracts) (fs : List (Var × Option Callable))
    (lspecs : List (Var × FunSpec)) : List (Var × LocalFn) → Prop
  | [] => True
  | (f, l) :: ls =>
    ((fs.lookup f).isNone ∧ ∃ s, lspecs.lookup f = some s ∧
      LocalLink s S f l.outer l.kinds l.res) ∧ LocalSpecsOk S fs lspecs ls

/-- The contract of a loop of `locals`. -/
theorem LocalSpecsOk.get {S : Contracts} {fs : List (Var × Option Callable)}
    {lspecs : List (Var × FunSpec)} {f : Var} {l : LocalFn} :
    ∀ {ls : List (Var × LocalFn)}, LocalSpecsOk S fs lspecs ls →
      ls.lookup f = some l → (fs.lookup f).isNone ∧ ∃ s, lspecs.lookup f = some s ∧
        LocalLink s S f l.outer l.kinds l.res
  | [], _, h => by simp at h
  | (f', l') :: ls, ⟨h0, h1⟩, h => by
    simp only [List.lookup] at h
    split at h
    case h_1 hf =>
      simp only [Option.some.injEq] at h
      subst h
      rw [beq_iff_eq.mp hf]
      exact h0
    case h_2 => exact LocalSpecsOk.get h1 h

/-- The loops in `bodyEnv`: their names aren't those of functions of `Γ`. -/
theorem localsOk_bodyEnv {S : Contracts} {ρ : Diva.Env} {spost : Store → List Value → Prop}
    {Γ : List RecFun} {fs : List (Var × Option Callable)} {lspecs : List (Var × FunSpec)}
    {locals : List (Var × LocalFn)} (hfs : NamesOk ρ Γ fs)
    (h : LocalSpecsOk S fs lspecs locals) :
    LocalsOk S locals (bodyEnv ρ μ spost Γ lspecs) := by
  intro f l hf
  obtain ⟨hnf, s, hs, c, hc, hl⟩ := h.get hf
  refine ⟨c, hc, fun E os hos => ?_⟩
  have hat : specAt Γ lspecs f = some s := by
    simp [specAt, hfs.absent (Option.isNone_iff_eq_none.mp hnf), hs]
  rw [specOf_bodyEnv hat]
  exact hl E os hos

/-- `vc` proves the body `e` of a function whose parameters are `ps`, with their kinds,
    where the global variables `gs` are at their addresses. `post` is on the result and the
    store at the end. `int`: the result is an integer. -/
theorem vc_body {S : Contracts} {Γ : List RecFun} {e : Expr} {K : CPost} {ρ : Diva.Env}
    {μ : Store} (ps : List (Var × SlotKind)) (gs : List (Var × Nat))
    (post : Value → Store → Prop)
    (fs : List (Var × Option Callable)) (lspecs : List (Var × FunSpec))
    (locals : List (Var × LocalFn)) (int : Bool) (f : Formula)
    (hf : simplify (vc locals fs (params ps gs) 0 e resultPost int) = f)
    (hp : ps.all (holds ρ) = true) (hg : gs.all (holdsRef ρ) = true)
    (hfs : NamesOk ρ Γ fs) (hl : LocalSpecsOk S fs lspecs locals)
    (hK : ∀ v μ', post v μ' → K (.val v) μ')
    (h : f.denote (bodyEnv ρ μ (fun μ' vs => match vs with | [v] => post v μ' | _ => False)
      Γ lspecs)) :
    wp S Γ e K ρ μ := by
  subst hf
  apply vc_sound ((simplify_sound _ _).mp h) (funsOk_top hfs) (localsOk_bodyEnv hfs hl) rfl
    (agree_params hp hg) (sbelow_params ps gs) rfl
  intro ns st s c μ' hq hc hst
  subst hst
  cases s
  case bool p =>
    obtain ⟨v, rfl, b, rfl, hpb⟩ := hc
    simp only [resultPost, Formula.denote] at hq
    cases b
    case true => simpa [VTerm.denote, BTerm.denote] using hK _ _ (hq.1 (hpb.mp rfl))
    case false =>
      have hnp : ¬ p.denote (Formula.Env.pushAll _ ns) := fun hp => by simpa using hpb.mpr hp
      simpa [VTerm.denote, BTerm.denote] using hK _ _ (hq.2 hnp)
  all_goals
    simp only [resultPost] at hq
    split at hq
    case h_2 => exact hq.elim
    case h_1 t ha =>
      obtain ⟨v, rfl, hv⟩ := SVal.of_not_fn hc (asArg_not_fn ha)
      obtain rfl := asArg_is ha hv
      exact hK _ _ hq

/-- `vc_body_unit` for a function that reads or writes the global variables `gs`. `post`
    is on the store at the end. -/
theorem vc_body_unit {S : Contracts} {Γ : List RecFun} {e : Expr} {K : CPost}
    {ρ : Diva.Env} {μ : Store} (ps : List (Var × SlotKind)) (gs : List (Var × Nat))
    (post : Store → Prop) (fs : List (Var × Option Callable)) (lspecs : List (Var × FunSpec))
    (locals : List (Var × LocalFn)) (f : Formula)
    (hf : simplify (vc locals fs (params ps gs) 0 e fun st _ => .post st []) = f)
    (hp : ps.all (holds ρ) = true) (hg : gs.all (holdsRef ρ) = true)
    (hfs : NamesOk ρ Γ fs) (hl : LocalSpecsOk S fs lspecs locals)
    (hK : ∀ c μ', post μ' → K c μ')
    (h : f.denote (bodyEnv ρ μ (fun μ' _ => post μ') Γ lspecs)) :
    wp S Γ e K ρ μ := by
  subst hf
  apply vc_sound ((simplify_sound _ _).mp h) (funsOk_top hfs) (localsOk_bodyEnv hfs hl) rfl
    (agree_params hp hg) (sbelow_params ps gs) rfl
  intro ns st _ c μ' hq _ hst
  subst hst
  exact hK c _ hq

end Diva.Vc
