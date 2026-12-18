import Diva.Verify.Simplify
import Diva.Verify.Wp

/-!
# Proof obligations as formulas (trusted)

`vc fs σ n e Q` is a `Formula` that implies `wp S Γ e K` (`vc_sound`), where `fs` are the
names of the functions of `Γ`. It covers integers, booleans, `let`, `if`, `assert` and the
binary operators. On other code it gives `ff`. `vc_body` applies it to the body of a
function on integers, for `diva prove`.

`gen` computes three things for `e`: the facts that define its numbered integers
(`hyps`), the condition for `e` to run without failure (`safe`), and its value (`val`).
A `let` gets a numbered integer equal to its value, so the formula never copies the
value. An `if` that gives an integer or a boolean gets one too, equal to the value of
the branch taken. So the code after an `if` is in the formula once, and the size of the
formula is linear in the size of the program.
-/

namespace Diva.Vc

open Formula

/-- The value of a program expression, as a formula sees it. -/
inductive SVal where
  | int (t : Term)
  | bool (p : Formula)
  | unit
  deriving Repr, Inhabited

/-- `v` is the value that `s` stands for in `ρ`. -/
def SVal.Is (ρ : Formula.Env) : SVal → Value → Prop
  | .int t, v => v = .int (t.denote ρ)
  | .bool p, v => ∃ b, v = .bool b ∧ (b = true ↔ p.denote ρ)
  | .unit, v => v = .unit

/-- Each numbered integer of `s` is one of the first `k`. -/
def SVal.Below (k : Nat) : SVal → Prop
  | .int t => t.Below k
  | .bool p => p.Below k
  | .unit => True

/-- What `gen` gives for an expression. -/
structure Gen where
  /-- The fact on each numbered integer that `e` introduces, in order. -/
  hyps : List Formula
  /-- `e` runs without failure. -/
  safe : Formula
  /-- The value of `e`. -/
  val : SVal
  deriving Repr, Inhabited

/-- The condition and the value of `op` on `a` and `b`. `none` if the operands have
    sorts that `op` doesn't take. -/
def binVal : BinOp → SVal → SVal → Option (Formula × SVal)
  | .add, .int a, .int b => some (.tt, .int (.add a b))
  | .sub, .int a, .int b => some (.tt, .int (.sub a b))
  | .mul, .int a, .int b => some (.tt, .int (.mul a b))
  | .div, .int a, .int b => some (.not (.eq b (.lit 0)), .int (.div a b))
  | .mod, .int a, .int b => some (.not (.eq b (.lit 0)), .int (.mod a b))
  | .eq, .int a, .int b => some (.tt, .bool (.eq a b))
  | .ne, .int a, .int b => some (.tt, .bool (.not (.eq a b)))
  | .lt, .int a, .int b => some (.tt, .bool (.lt a b))
  | .le, .int a, .int b => some (.tt, .bool (.le a b))
  | .gt, .int a, .int b => some (.tt, .bool (.lt b a))
  | .ge, .int a, .int b => some (.tt, .bool (.le b a))
  | .eq, .bool p, .bool q => some (.tt, .bool (.iff p q))
  | .ne, .bool p, .bool q => some (.tt, .bool (.not (.iff p q)))
  | .eq, .unit, .unit => some (.tt, .bool .tt)
  | .ne, .unit, .unit => some (.tt, .bool .ff)
  | _, _, _ => none

/-- The formula of a boolean value. `none` for another sort. -/
def SVal.asBool : SVal → Option Formula
  | .bool p => some p
  | _ => none

/-- The boolean that the numbered integer `m` stands for: it isn't `0`. -/
def isTrue (m : Nat) : Formula := .not (.eq (.tmp m) (.lit 0))

/-- The value `s` of a `let`, as the numbered integer `m`, with its fact. A `unit`
    needs no integer. -/
def nameVal (m : Nat) : SVal → List Formula × SVal
  | .int t => ([.eq (.tmp m) t], .int (.tmp m))
  | .bool p => ([.iff (isTrue m) p], .bool (isTrue m))
  | .unit => ([], .unit)

/-- The value of `if p then a else b`, as the numbered integer `m`, with its fact.
    `none` if the branches give values of different sorts. -/
def joinVal (m : Nat) (p : Formula) : SVal → SVal → Option (List Formula × SVal)
  | .int a, .int b =>
    some ([.and (.imp p (.eq (.tmp m) a)) (.imp (.not p) (.eq (.tmp m) b))], .int (.tmp m))
  | .bool a, .bool b =>
    some ([.and (.imp p (.iff (isTrue m) a)) (.imp (.not p) (.iff (isTrue m) b))],
      .bool (isTrue m))
  | .unit, .unit => some ([], .unit)
  | _, _ => none

/-- The hyps, the condition and the value of `e`. `σ` gives the value of each name in
    scope. A name of `fs`, the functions with a contract, isn't covered. The numbered
    integers of `e` start at `n`. -/
def gen (fs : List Var) (σ : List (Var × SVal)) (n : Nat) : Expr → Option Gen
  | .int k => some ⟨[], .tt, .int (.lit k)⟩
  | .bool b => some ⟨[], .tt, .bool (if b then .tt else .ff)⟩
  | .unit => some ⟨[], .tt, .unit⟩
  | .var x => if fs.contains x then none else (σ.lookup x).map fun s => ⟨[], .tt, s⟩
  | .binop op a b => do
    let ga ← gen fs σ n a
    let gb ← gen fs σ (n + ga.hyps.length) b
    let (c, v) ← binVal op ga.val gb.val
    return ⟨ga.hyps ++ gb.hyps, .and ga.safe (.and gb.safe c), v⟩
  | .letin x a b => do
    let ga ← gen fs σ n a
    let m := n + ga.hyps.length
    let (hx, sx) := nameVal m ga.val
    let gb ← gen fs ((x, sx) :: σ) (m + hx.length) b
    return ⟨ga.hyps ++ (hx ++ gb.hyps), .and ga.safe gb.safe, gb.val⟩
  | .ite c t e => do
    let gc ← gen fs σ n c
    let p ← gc.val.asBool
    let gt ← gen fs σ (n + gc.hyps.length) t
    let ge ← gen fs σ (n + gc.hyps.length + gt.hyps.length) e
    let (hv, v) ← joinVal (n + gc.hyps.length + gt.hyps.length + ge.hyps.length) p gt.val ge.val
    return ⟨gc.hyps ++ (gt.hyps ++ (ge.hyps ++ hv)),
      .and gc.safe (.and (.imp p gt.safe) (.imp (.not p) ge.safe)), v⟩
  | .assert c => do
    let gc ← gen fs σ n c
    let p ← gc.val.asBool
    return ⟨gc.hyps, .and gc.safe p, .unit⟩
  | _ => none

/-- `p` under an `allTmp` for each fact of `hs`. -/
def wrap : List Formula → Formula → Formula
  | [], p => p
  | h :: hs, p => .allTmp h (wrap hs p)

/-- The proof obligation of `e` for the postcondition `Q`: `e` runs without failure, and
    `Q` holds for its value. `ff` if `gen` doesn't cover `e`. -/
def vc (fs : List Var) (σ : List (Var × SVal)) (n : Nat) (e : Expr) (Q : SVal → Formula) :
    Formula :=
  match gen fs σ n e with
  | some g => wrap g.hyps (.and g.safe (Q g.val))
  | none => .ff

/-! ## Soundness -/

/-- The names of `σ` have the values that `σ` gives them, in `ρ` and `ρF`. -/
def Agree (σ : List (Var × SVal)) (ρ : Diva.Env) (ρF : Formula.Env) : Prop :=
  ∀ x s, σ.lookup x = some s → ∃ v, ρ.lookup x = some v ∧ s.Is ρF v

/-- Each value of `σ` only reads the first `k` numbered integers. -/
def SBelow (k : Nat) (σ : List (Var × SVal)) : Prop := ∀ p ∈ σ, p.2.Below k

/-- `ns` are integers for the facts `hs`, from `ρ`, and each fact holds. -/
def HypsHold : List Formula → Formula.Env → List Int → Prop
  | [], _, [] => True
  | h :: hs, ρ, n :: ns => h.denote (ρ.push n) ∧ HypsHold hs (ρ.push n) ns
  | _, _, _ => False

/-- The facts `hs`, from the numbered integer `k` on: each one reads the integers before
    it and its own, and some integer makes it true. -/
def HypsOk : Nat → List Formula → Prop
  | _, [] => True
  | k, h :: hs => h.Below (k + 1) ∧
      (∀ ρ : Formula.Env, ρ.tmps.length = k → ∃ n, h.denote (ρ.push n)) ∧ HypsOk (k + 1) hs

/-- What `gen` gives from `n` is well formed. -/
structure Gen.Ok (n : Nat) (g : Gen) : Prop where
  hyps : HypsOk n g.hyps
  safe : g.safe.Below (n + g.hyps.length)
  val : g.val.Below (n + g.hyps.length)

/-! ### Numbered integers added at the end -/

theorem pushAll_nil (ρ : Formula.Env) : ρ.pushAll [] = ρ := by
  simp [Formula.Env.pushAll]

theorem pushAll_append (ρ : Formula.Env) (a b : List Int) :
    (ρ.pushAll a).pushAll b = ρ.pushAll (a ++ b) := by
  simp [Formula.Env.pushAll, List.append_assoc]

theorem push_pushAll (ρ : Formula.Env) (n : Int) (ns : List Int) :
    (ρ.push n).pushAll ns = ρ.pushAll (n :: ns) := by
  simp [Formula.Env.push, pushAll_append]

theorem length_pushAll (ρ : Formula.Env) (ns : List Int) :
    (ρ.pushAll ns).tmps.length = ρ.tmps.length + ns.length := by
  simp [Formula.Env.pushAll]

theorem denote_pushAll₂ {p : Formula} {ρ : Formula.Env} (a b : List Int)
    (h : p.Below ρ.tmps.length) : p.denote ((ρ.pushAll a).pushAll b) ↔ p.denote ρ := by
  rw [pushAll_append]
  exact Formula.denote_pushAll _ ρ h

theorem denote_pushAll₃ {p : Formula} {ρ : Formula.Env} (a b c : List Int)
    (h : p.Below ρ.tmps.length) :
    p.denote (((ρ.pushAll a).pushAll b).pushAll c) ↔ p.denote ρ := by
  rw [pushAll_append, pushAll_append]
  exact Formula.denote_pushAll _ ρ h

theorem SVal.Below.mono {k l : Nat} (hkl : k ≤ l) : ∀ {s : SVal}, s.Below k → s.Below l
  | .int _, h => Term.Below.mono hkl h
  | .bool _, h => Formula.Below.mono hkl h
  | .unit, _ => trivial

theorem SVal.is_pushAll {ρ : Formula.Env} (ns : List Int) {v : Value} :
    ∀ {s : SVal}, s.Below ρ.tmps.length → (s.Is (ρ.pushAll ns) v ↔ s.Is ρ v)
  | .int _, h => by simp only [SVal.Is, Term.denote_pushAll ρ ns h]
  | .bool _, h => by simp only [SVal.Is, Formula.denote_pushAll ns ρ h]
  | .unit, _ => Iff.rfl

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
    (h : Agree σ ρ ρF) (hσ : SBelow ρF.tmps.length σ) (ns : List Int) :
    Agree σ ρ (ρF.pushAll ns) := by
  intro x s hs
  obtain ⟨v, hv, his⟩ := h x s hs
  obtain ⟨y, hy⟩ := lookup_mem hs
  exact ⟨v, hv, (SVal.is_pushAll ns (hσ _ hy)).mpr his⟩

theorem SBelow.mono {k l : Nat} (hkl : k ≤ l) {σ : List (Var × SVal)} (h : SBelow k σ) :
    SBelow l σ :=
  fun p hp => (h p hp).mono hkl

theorem HypsHold.length : ∀ {hs : List Formula} {ρ : Formula.Env} {ns : List Int},
    HypsHold hs ρ ns → ns.length = hs.length
  | [], _, [], _ => rfl
  | _ :: _, _, _ :: _, ⟨_, h⟩ => by simp [HypsHold.length h]

/-- The integers of the facts `a ++ b` are those of `a`, then those of `b`. -/
theorem HypsHold.split : ∀ {a b : List Formula} {ρ : Formula.Env} {ns : List Int},
    HypsHold (a ++ b) ρ ns →
      ∃ na nb, ns = na ++ nb ∧ HypsHold a ρ na ∧ HypsHold b (ρ.pushAll na) nb
  | [], _, ρ, ns, h => ⟨[], ns, rfl, trivial, by rw [pushAll_nil]; exact h⟩
  | _ :: _, _, _, [], h => h.elim
  | _ :: a, b, ρ, n :: ns, ⟨hh, hrest⟩ => by
    obtain ⟨na, nb, rfl, ha, hb⟩ := HypsHold.split (a := a) (b := b) hrest
    refine ⟨n :: na, nb, rfl, ⟨hh, ha⟩, ?_⟩
    rw [← push_pushAll]
    exact hb

theorem HypsOk.append : ∀ {k l : Nat} {a b : List Formula},
    HypsOk k a → HypsOk l b → l = k + a.length → HypsOk k (a ++ b)
  | _, _, [], _, _, hb, hl => by simp at hl; subst hl; exact hb
  | k, l, _ :: a, b, ⟨h1, h2, ha⟩, hb, hl => ⟨h1, h2, HypsOk.append ha hb (by simp at hl; omega)⟩

/-- `wrap hs p` gives integers for the facts `hs`, where `p` holds. -/
theorem wrap_sound : ∀ {hs : List Formula} {k : Nat} {ρ : Formula.Env} {p : Formula},
    HypsOk k hs → ρ.tmps.length = k → (wrap hs p).denote ρ →
      ∃ ns, HypsHold hs ρ ns ∧ p.denote (ρ.pushAll ns)
  | [], _, ρ, _, _, _, h => ⟨[], trivial, by rw [pushAll_nil]; exact h⟩
  | _ :: _, k, ρ, _, ⟨_, hsat, hok⟩, hk, h => by
    obtain ⟨n, hn⟩ := hsat ρ hk
    have hk' : (ρ.push n).tmps.length = k + 1 := by
      simp [Formula.Env.push, length_pushAll, hk]
    obtain ⟨ns, hns, hp⟩ := wrap_sound hok hk' (h n hn)
    exact ⟨n :: ns, ⟨hn, hns⟩, by rw [← push_pushAll]; exact hp⟩

/-! ### The facts of `nameVal`, `joinVal` and `binVal` -/

theorem tmp_push (ρ : Formula.Env) (n : Int) :
    (Term.tmp ρ.tmps.length).denote (ρ.push n) = n := by
  simp [Term.denote, Formula.Env.push, Formula.Env.pushAll]

/-- `tmp_push`, with `push` unfolded. -/
theorem tmp_pushAll (ρ : Formula.Env) (n : Int) :
    (Term.tmp ρ.tmps.length).denote (ρ.pushAll [n]) = n :=
  tmp_push ρ n

theorem isTrue_push (ρ : Formula.Env) (n : Int) :
    (isTrue ρ.tmps.length).denote (ρ.push n) ↔ n ≠ 0 := by
  show ¬ (Term.tmp _).denote (ρ.push n) = (Term.lit 0).denote (ρ.push n) ↔ _
  rw [tmp_push]
  rfl

/-- `true` stands for `1`, `false` for `0`. -/
def ofBool (b : Prop) [Decidable b] : Int := if b then 1 else 0

theorem nameVal_ok {m : Nat} {s : SVal} (hs : s.Below m) :
    HypsOk m (nameVal m s).1 ∧ (nameVal m s).2.Below (m + (nameVal m s).1.length) := by
  cases s with
  | int t =>
    refine ⟨⟨⟨Nat.lt_succ_self m, hs.mono (Nat.le_succ m)⟩, ?_, trivial⟩, Nat.lt_succ_self m⟩
    intro ρ hρ
    refine ⟨t.denote ρ, ?_⟩
    subst hρ
    simp only [Formula.denote, tmp_push]
    exact (Term.denote_pushAll ρ _ hs).symm
  | bool p =>
    refine ⟨⟨⟨⟨Nat.lt_succ_self m, trivial⟩, hs.mono (Nat.le_succ m)⟩, ?_, trivial⟩,
      ⟨Nat.lt_succ_self m, trivial⟩⟩
    intro ρ hρ
    subst hρ
    classical
    refine ⟨ofBool (p.denote ρ), ?_⟩
    simp only [Formula.denote, Formula.denote_pushAll _ ρ hs, Formula.Env.push] at *
    rw [show (isTrue ρ.tmps.length).denote (ρ.pushAll [ofBool (p.denote ρ)]) ↔ _ from
      isTrue_push ρ _]
    by_cases hp : p.denote ρ <;> simp [ofBool, hp]
  | unit => exact ⟨trivial, trivial⟩

theorem nameVal_sound {ρ : Formula.Env} {s : SVal} {v : Value} {ns : List Int}
    (hs : s.Below ρ.tmps.length) (hh : HypsHold (nameVal ρ.tmps.length s).1 ρ ns)
    (hv : s.Is ρ v) : (nameVal ρ.tmps.length s).2.Is (ρ.pushAll ns) v := by
  cases s with
  | int t =>
    obtain ⟨n, rfl⟩ : ∃ n, ns = [n] := by
      cases ns with
      | nil => exact hh.elim
      | cons n ns => cases ns with
        | nil => exact ⟨n, rfl⟩
        | cons _ _ => exact hh.2.elim
    have hn : n = t.denote ρ := by
      have h1 := hh.1
      simp only [Formula.denote, tmp_push] at h1
      rw [h1]
      exact Term.denote_pushAll ρ _ hs
    show v = .int ((Term.tmp ρ.tmps.length).denote (ρ.pushAll [n]))
    rw [show (Term.tmp ρ.tmps.length).denote (ρ.pushAll [n]) = n from tmp_push ρ n, hn]
    exact hv
  | bool p =>
    obtain ⟨n, rfl⟩ : ∃ n, ns = [n] := by
      cases ns with
      | nil => exact hh.elim
      | cons n ns => cases ns with
        | nil => exact ⟨n, rfl⟩
        | cons _ _ => exact hh.2.elim
    have hn := hh.1
    simp only [Formula.denote, Formula.Env.push] at hn
    rw [Formula.denote_pushAll _ ρ hs] at hn
    obtain ⟨b, rfl, hb⟩ := hv
    exact ⟨b, rfl, hb.trans hn.symm⟩
  | unit =>
    cases ns with
    | nil => rw [pushAll_nil]; exact hv
    | cons _ _ => exact hh.elim

/-- The integers of no fact: none. -/
theorem HypsHold.nil {ρ : Formula.Env} {ns : List Int} (h : HypsHold [] ρ ns) : ns = [] := by
  cases ns with
  | nil => rfl
  | cons _ _ => exact h.elim

/-- The integer of one fact. -/
theorem HypsHold.single {f : Formula} {ρ : Formula.Env} {ns : List Int}
    (h : HypsHold [f] ρ ns) : ∃ n, ns = [n] ∧ f.denote (ρ.push n) := by
  match ns, h with
  | [n], ⟨hf, _⟩ => exact ⟨n, rfl, hf⟩

theorem joinVal_ok {m : Nat} {p : Formula} {a b : SVal} {hv : List Formula} {v : SVal}
    (h : joinVal m p a b = some (hv, v)) (hp : p.Below m) (ha : a.Below m) (hb : b.Below m) :
    HypsOk m hv ∧ v.Below (m + hv.length) := by
  have hm : m < m + 1 := Nat.lt_succ_self m
  have hp' := hp.mono (Nat.le_succ m)
  cases a with
  | int a =>
    cases b with
    | int b =>
      simp only [joinVal, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨⟨⟨⟨hp', hm, ha.mono (Nat.le_succ m)⟩, ⟨hp', hm, hb.mono (Nat.le_succ m)⟩⟩,
        ?_, trivial⟩, hm⟩
      intro ρ hρ
      subst hρ
      classical
      refine ⟨if p.denote ρ then a.denote ρ else b.denote ρ, ?_⟩
      simp only [Formula.denote, Formula.Env.push,
        Formula.denote_pushAll _ ρ hp, Term.denote_pushAll ρ _ ha, Term.denote_pushAll ρ _ hb]
      by_cases hpd : p.denote ρ <;> simp [hpd, tmp_pushAll]
    | bool _ | unit => simp [joinVal] at h
  | bool a =>
    cases b with
    | bool b =>
      simp only [joinVal, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨⟨⟨⟨hp', ⟨hm, trivial⟩, ha.mono (Nat.le_succ m)⟩,
        ⟨hp', ⟨hm, trivial⟩, hb.mono (Nat.le_succ m)⟩⟩, ?_, trivial⟩, ⟨hm, trivial⟩⟩
      intro ρ hρ
      subst hρ
      classical
      refine ⟨if (if p.denote ρ then a.denote ρ else b.denote ρ) then 1 else 0, ?_⟩
      have hT := isTrue_push ρ (if (if p.denote ρ then a.denote ρ else b.denote ρ) then 1 else 0)
      simp only [Formula.denote, Formula.Env.push] at hT ⊢
      rw [hT, Formula.denote_pushAll _ ρ hp, Formula.denote_pushAll _ ρ ha,
        Formula.denote_pushAll _ ρ hb]
      by_cases hpd : p.denote ρ <;> by_cases had : a.denote ρ <;> by_cases hbd : b.denote ρ <;>
        simp [hpd, had, hbd]
    | int _ | unit => simp [joinVal] at h
  | unit =>
    cases b with
    | unit =>
      simp only [joinVal, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨trivial, trivial⟩
    | int _ | bool _ => simp [joinVal] at h

theorem joinVal_sound {ρ : Formula.Env} {p : Formula} {a b : SVal} {hv : List Formula}
    {s : SVal} {ns : List Int}
    (h : joinVal ρ.tmps.length p a b = some (hv, s)) (hp : p.Below ρ.tmps.length)
    (ha : a.Below ρ.tmps.length) (hb : b.Below ρ.tmps.length) (hh : HypsHold hv ρ ns) :
    ∀ v, (p.denote ρ → a.Is ρ v → s.Is (ρ.pushAll ns) v) ∧
      (¬ p.denote ρ → b.Is ρ v → s.Is (ρ.pushAll ns) v) := by
  intro v
  cases a with
  | int a =>
    cases b with
    | int b =>
      simp only [joinVal, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨n, rfl, hf⟩ := hh.single
      simp only [Formula.denote, Formula.Env.push, Formula.denote_pushAll _ ρ hp] at hf
      have ht : (Term.tmp ρ.tmps.length).denote (ρ.pushAll [n]) = n := tmp_push ρ n
      rw [ht, Term.denote_pushAll ρ _ ha, Term.denote_pushAll ρ _ hb] at hf
      simp only [SVal.Is, ht]
      exact ⟨fun hpd hva => hva.trans (by rw [hf.1 hpd]),
        fun hpd hvb => hvb.trans (by rw [hf.2 hpd])⟩
    | bool _ | unit => simp [joinVal] at h
  | bool a =>
    cases b with
    | bool b =>
      simp only [joinVal, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨n, rfl, hf⟩ := hh.single
      simp only [Formula.denote, Formula.Env.push, Formula.denote_pushAll _ ρ hp,
        Formula.denote_pushAll _ ρ ha, Formula.denote_pushAll _ ρ hb] at hf
      refine ⟨fun hpd ⟨x, hx, hxa⟩ => ⟨x, hx, hxa.trans (hf.1 hpd).symm⟩,
        fun hpd ⟨x, hx, hxb⟩ => ⟨x, hx, hxb.trans (hf.2 hpd).symm⟩⟩
    | int _ | unit => simp [joinVal] at h
  | unit =>
    cases b with
    | unit =>
      simp only [joinVal, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [hh.nil, pushAll_nil]
      exact ⟨fun _ hv => hv, fun _ hv => hv⟩
    | int _ | bool _ => simp [joinVal] at h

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
    | bool _ | unit => cases op <;> simp [binVal] at h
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
    | int _ | unit => cases op <;> simp [binVal] at h
  | unit =>
    cases b with
    | unit =>
      simp only [SVal.Is] at ha hb
      subst ha hb
      cases op <;> simp only [binVal, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
        obtain ⟨rfl, rfl⟩ := h <;> simp_all [SVal.Is, Formula.denote, BinOp.denote]
    | int _ | bool _ => cases op <;> simp [binVal] at h

/-! ### `gen` -/

theorem asBool_some {s : SVal} {p : Formula} (h : s.asBool = some p) : s = .bool p := by
  cases s with
  | bool q =>
    simp only [SVal.asBool, Option.some.injEq] at h
    rw [h]
  | int _ | unit => simp [SVal.asBool] at h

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

/-- What `gen` gives for a name. -/
theorem gen_var {fs : List Var} {σ : List (Var × SVal)} {n : Nat} {x : Var} {g : Gen}
    (hg : gen fs σ n (.var x) = some g) :
    fs.contains x = false ∧ ∃ s, σ.lookup x = some s ∧ g = ⟨[], .tt, s⟩ := by
  simp only [gen] at hg
  split at hg
  case isTrue => cases hg
  case isFalse hf =>
    simp only [Option.map_eq_some_iff] at hg
    obtain ⟨s, hs, rfl⟩ := hg
    exact ⟨by simpa using hf, s, hs, rfl⟩

theorem gen_ok {fs : List Var} : ∀ {e : Expr} {σ : List (Var × SVal)} {n : Nat} {g : Gen},
    gen fs σ n e = some g → SBelow n σ → g.Ok n
  | .int _, _, _, _, hg, _ => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    exact ⟨trivial, trivial, trivial⟩
  | .bool b, _, _, _, hg, _ => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    exact ⟨trivial, trivial, by cases b <;> trivial⟩
  | .unit, _, _, _, hg, _ => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    exact ⟨trivial, trivial, trivial⟩
  | .var x, σ, n, g, hg, hσ => by
    obtain ⟨_, s, hs, rfl⟩ := gen_var hg
    obtain ⟨y, hy⟩ := lookup_mem hs
    exact ⟨trivial, trivial, by simpa using hσ _ hy⟩
  | .binop op a b, σ, n, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, gb, hgb, ⟨c, v⟩, hbv, rfl⟩ := hg
    have oka := gen_ok hga hσ
    have okb := gen_ok hgb (hσ.mono (Nat.le_add_right _ _))
    have hle : n + ga.hyps.length ≤ n + ga.hyps.length + gb.hyps.length := Nat.le_add_right _ _
    obtain ⟨hc, hv⟩ := binVal_ok hbv (oka.val.mono hle) okb.val
    refine ⟨HypsOk.append oka.hyps okb.hyps rfl, ?_, ?_⟩
    · simp only [List.length_append, ← Nat.add_assoc]
      exact ⟨oka.safe.mono hle, okb.safe, hc⟩
    · simp only [List.length_append, ← Nat.add_assoc]
      exact hv
  | .letin x a b, σ, n, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, gb, hgb, rfl⟩ := hg
    have oka := gen_ok hga hσ
    obtain ⟨hxok, hxb⟩ := nameVal_ok oka.val
    have okb := gen_ok hgb (SBelow.cons hxb (hσ.mono (by omega)))
    refine ⟨HypsOk.append oka.hyps (HypsOk.append hxok okb.hyps rfl) rfl, ?_, ?_⟩
    · simp only [List.length_append, ← Nat.add_assoc]
      exact ⟨oka.safe.mono (by omega), okb.safe⟩
    · simp only [List.length_append, ← Nat.add_assoc]
      exact okb.val
  | .ite c t e, σ, n, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gc, hgc, p, hp, gt, hgt, ge, hge, ⟨hv, v⟩, hj, rfl⟩ := hg
    have okc := gen_ok hgc hσ
    have okt := gen_ok hgt (hσ.mono (by omega))
    have oke := gen_ok hge (hσ.mono (by omega))
    have hpb : p.Below (n + gc.hyps.length) := by
      have h := okc.val
      rw [asBool_some hp] at h
      exact h
    obtain ⟨hvok, hvb⟩ :=
      joinVal_ok hj (hpb.mono (by omega)) (okt.val.mono (by omega)) oke.val
    refine ⟨HypsOk.append okc.hyps (HypsOk.append okt.hyps (HypsOk.append oke.hyps hvok rfl) rfl)
      rfl, ?_, ?_⟩
    · simp only [List.length_append, ← Nat.add_assoc]
      exact ⟨okc.safe.mono (by omega), ⟨hpb.mono (by omega), okt.safe.mono (by omega)⟩,
        ⟨hpb.mono (by omega), oke.safe.mono (by omega)⟩⟩
    · simp only [List.length_append, ← Nat.add_assoc]
      exact hvb
  | .assert c, σ, n, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gc, hgc, p, hp, rfl⟩ := hg
    have okc := gen_ok hgc hσ
    have hpb : p.Below (n + gc.hyps.length) := by
      have h := okc.val
      rw [asBool_some hp] at h
      exact h
    exact ⟨okc.hyps, ⟨okc.safe, hpb⟩, trivial⟩
  | .app .., _, _, _, hg, _ | .lam .., _, _, _, hg, _ | .letrec .., _, _, _, hg, _
  | .letand .., _, _, _, hg, _ | .nil, _, _, _, hg, _ | .cons .., _, _, _, hg, _
  | .matchList .., _, _, _, hg, _ | .alloc .., _, _, _, hg, _ | .get .., _, _, _, hg, _
  | .set .., _, _, _, hg, _ | .len .., _, _, _, hg, _ | .listLen .., _, _, _, hg, _
  | .ref .., _, _, _, hg, _ | .deref .., _, _, _, hg, _ | .assign .., _, _, _, hg, _
  | .ctor .., _, _, _, hg, _ | .raise .., _, _, _, hg, _ | .tryw .., _, _, _, hg, _
  | .ctorCase .., _, _, _, hg, _ | .record .., _, _, _, hg, _ | .field .., _, _, _, hg, _
  | .setField .., _, _, _, hg, _ => by simp [gen] at hg

/-- What `assert c` needs, when `c` isn't the literal `false`. -/
theorem wp_assert {S : Contracts} {Γ : List RecFun} {c : Expr} {K : CPost} {ρ : Diva.Env}
    {μ : Store} (hc : c ≠ .bool false) :
    wp S Γ (.assert c) K ρ μ =
      wp S Γ c (fun cc μ₁ => cc.value = .bool true ∧ K (.val .unit) μ₁) ρ μ := by
  rw [wp.eq_def]
  split <;> simp_all

/-- A name that isn't a name of `Γ` isn't found in `Γ`. -/
theorem find_none {Γ : List RecFun} {x : Var} (h : (Γ.map (·.name)).contains x = false) :
    Γ.find? (·.name == x) = none := by
  simpa [List.find?_eq_none] using h

theorem gen_sound {S : Contracts} {Γ : List RecFun} :
    ∀ {e : Expr} {σ : List (Var × SVal)} {n : Nat} {g : Gen}, gen (Γ.map (·.name)) σ n e = some g →
    ∀ {ρF : Formula.Env} {ρ : Diva.Env} {μ : Store} {K : CPost} {ns : List Int},
      ρF.tmps.length = n → Agree σ ρ ρF → SBelow n σ →
      HypsHold g.hyps ρF ns → g.safe.denote (ρF.pushAll ns) →
      (∀ v, g.val.Is (ρF.pushAll ns) v → K (.val v) μ) → wp S Γ e K ρ μ
  | .int k, _, _, _, hg, _, _, _, _, _, _, _, _, _, _, hK => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    simp only [wp]
    exact hK _ rfl
  | .bool b, _, _, _, hg, _, _, _, _, _, _, _, _, _, _, hK => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    simp only [wp]
    exact hK _ ⟨b, rfl, by cases b <;> simp [Formula.denote]⟩
  | .unit, _, _, _, hg, _, _, _, _, _, _, _, _, _, _, hK => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    simp only [wp]
    exact hK _ rfl
  | .var x, σ, n, g, hg, ρF, ρ, μ, K, ns, _, hag, _, hh, _, hK => by
    obtain ⟨hf, s, hs, rfl⟩ := gen_var hg
    obtain ⟨v, hv, his⟩ := hag x s hs
    rw [HypsHold.nil hh] at hK
    simp only [wp, find_none hf]
    exact ⟨v, hv, hK v (by rw [pushAll_nil]; exact his)⟩
  | .binop op a b, σ, n, g, hg, ρF, ρ, μ, K, ns, hn, hag, hσ, hh, hs, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, gb, hgb, ⟨c, sv⟩, hbv, rfl⟩ := hg
    have oka := gen_ok hga hσ
    obtain ⟨na, nb, rfl, ha, hb⟩ := HypsHold.split hh
    have hla : (ρF.pushAll na).tmps.length = n + ga.hyps.length := by
      rw [length_pushAll, hn, ha.length]
    rw [← pushAll_append] at hs hK
    obtain ⟨hsa, hsb, hc⟩ := hs
    have hsa' : ga.safe.denote (ρF.pushAll na) :=
      (Formula.denote_pushAll nb _ (by rw [hla]; exact oka.safe)).mp hsa
    have hag' := hag.pushAll (by rw [hn]; exact hσ) na
    simp only [wp]
    refine gen_sound hga hn hag hσ ha hsa' fun va hva => ?_
    refine gen_sound hgb hla hag' (hσ.mono (Nat.le_add_right _ _)) hb hsb fun vb hvb => ?_
    have hva' := (SVal.is_pushAll nb (by rw [hla]; exact oka.val)).mpr hva
    obtain ⟨v, hv, hsv⟩ := binVal_sound hbv hva' hvb hc
    exact ⟨v, hv, hK v hsv⟩
  | .letin x a b, σ, n, g, hg, ρF, ρ, μ, K, ns, hn, hag, hσ, hh, hs, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, gb, hgb, rfl⟩ := hg
    have oka := gen_ok hga hσ
    obtain ⟨_, hxb⟩ := nameVal_ok oka.val
    obtain ⟨na, nxb, rfl, ha, hxbh⟩ := HypsHold.split hh
    obtain ⟨nx, nb, rfl, hx, hb⟩ := HypsHold.split hxbh
    have hla : (ρF.pushAll na).tmps.length = n + ga.hyps.length := by
      rw [length_pushAll, hn, ha.length]
    have hlx : ((ρF.pushAll na).pushAll nx).tmps.length =
        n + ga.hyps.length + (nameVal (n + ga.hyps.length) ga.val).1.length := by
      rw [length_pushAll, hla, hx.length]
    rw [← pushAll_append, ← pushAll_append] at hs hK
    obtain ⟨hsa, hsb⟩ := hs
    have hsa' : ga.safe.denote (ρF.pushAll na) :=
      (denote_pushAll₂ nx nb (by rw [hla]; exact oka.safe)).mp hsa
    simp only [wp]
    refine gen_sound hga hn hag hσ ha hsa' fun va hva => ?_
    have hval : ga.val.Below (ρF.pushAll na).tmps.length := by rw [hla]; exact oka.val
    rw [← hla] at hx
    have hsx := nameVal_sound hval hx hva
    rw [hla] at hsx
    have hag' : Agree σ ρ ((ρF.pushAll na).pushAll nx) := by
      rw [pushAll_append]
      exact hag.pushAll (by rw [hn]; exact hσ) _
    exact gen_sound hgb hlx (hag'.cons hsx) (SBelow.cons hxb (hσ.mono (by omega))) hb hsb hK
  | .ite c t e, σ, n, g, hg, ρF, ρ, μ, K, ns, hn, hag, hσ, hh, hs, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gc, hgc, p, hp, gt, hgt, ge, hge, ⟨hv, sv⟩, hj, rfl⟩ := hg
    have hcv := asBool_some hp
    have okc := gen_ok hgc hσ
    have okt := gen_ok hgt (hσ.mono (by omega))
    have oke := gen_ok hge (hσ.mono (by omega))
    have hpb : p.Below (n + gc.hyps.length) := by
      have h := okc.val
      rw [hcv] at h
      exact h
    obtain ⟨nc, nr, rfl, hch, hr⟩ := HypsHold.split hh
    obtain ⟨nt, nr', rfl, hth, hr'⟩ := HypsHold.split hr
    obtain ⟨ne, nv, rfl, heh, hvh⟩ := HypsHold.split hr'
    -- the numbered integers after `c`, `t` and `e`
    have hlc : (ρF.pushAll nc).tmps.length = n + gc.hyps.length := by
      rw [length_pushAll, hn, hch.length]
    have hlt : ((ρF.pushAll nc).pushAll nt).tmps.length =
        n + gc.hyps.length + gt.hyps.length := by
      rw [length_pushAll, hlc, hth.length]
    have hle : (((ρF.pushAll nc).pushAll nt).pushAll ne).tmps.length =
        n + gc.hyps.length + gt.hyps.length + ge.hyps.length := by
      rw [length_pushAll, hlt, heh.length]
    rw [← pushAll_append, ← pushAll_append, ← pushAll_append] at hs hK
    obtain ⟨hsc, hst, hse⟩ := hs
    have hpc : p.Below (ρF.pushAll nc).tmps.length := by rw [hlc]; exact hpb
    have hsc' : gc.safe.denote (ρF.pushAll nc) :=
      (denote_pushAll₃ nt ne nv (by rw [hlc]; exact okc.safe)).mp hsc
    have hagc := hag.pushAll (by rw [hn]; exact hσ) nc
    have hagt : Agree σ ρ ((ρF.pushAll nc).pushAll nt) :=
      hagc.pushAll (by rw [hlc]; exact hσ.mono (by omega)) nt
    rw [← hle] at hj
    have hjs := joinVal_sound hj (by rw [hle]; exact hpb.mono (by omega))
      (by rw [hle]; exact okt.val.mono (by omega)) (by rw [hle]; exact oke.val) hvh
    simp only [wp]
    refine gen_sound hgc hn hag hσ hch hsc' fun vc hvc => ?_
    rw [hcv] at hvc
    obtain ⟨b, rfl, hb⟩ := hvc
    simp only [Callee.value]
    refine ⟨rfl, fun hbt => ?_, fun hbf => ?_⟩
    · obtain rfl : b = true := by cases hbt; rfl
      have hpd : p.denote (ρF.pushAll nc) := hb.mp rfl
      have hst' : gt.safe.denote ((ρF.pushAll nc).pushAll nt) :=
        (denote_pushAll₂ ne nv (by rw [hlt]; exact okt.safe)).mp
          (hst ((denote_pushAll₃ nt ne nv hpc).mpr hpd))
      refine gen_sound hgt hlc hagc (hσ.mono (by omega)) hth hst' fun v hv => ?_
      exact hK v ((hjs v).1 ((denote_pushAll₂ nt ne hpc).mpr hpd)
        ((SVal.is_pushAll ne (by rw [hlt]; exact okt.val)).mpr hv))
    · obtain rfl : b = false := by cases hbf; rfl
      have hpd : ¬ p.denote (ρF.pushAll nc) := fun h => by simpa using hb.mpr h
      have hse' : ge.safe.denote (((ρF.pushAll nc).pushAll nt).pushAll ne) :=
        (Formula.denote_pushAll nv _ (by rw [hle]; exact oke.safe)).mp
          (hse fun h => hpd ((denote_pushAll₃ nt ne nv hpc).mp h))
      refine gen_sound hge hlt hagt (hσ.mono (by omega)) heh hse' fun v hv => ?_
      exact hK v ((hjs v).2 (fun h => hpd ((denote_pushAll₂ nt ne hpc).mp h)) hv)
  | .assert c, σ, n, g, hg, ρF, ρ, μ, K, ns, hn, hag, hσ, hh, hs, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gc, hgc, p, hp, rfl⟩ := hg
    have hcv := asBool_some hp
    obtain ⟨hsc, hpd⟩ := hs
    by_cases hc : c = .bool false
    · subst hc
      simp only [gen, Option.some.injEq] at hgc
      subst hgc
      simp only [Bool.false_eq_true, ↓reduceIte, SVal.bool.injEq] at hcv
      subst hcv
      exact hpd.elim
    · rw [wp_assert hc]
      refine gen_sound hgc hn hag hσ hh hsc fun v hv => ?_
      rw [hcv] at hv
      obtain ⟨b, rfl, hb⟩ := hv
      obtain rfl : b = true := hb.mpr hpd
      exact ⟨rfl, hK .unit rfl⟩
  | .app .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _
  | .lam .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _
  | .letrec .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _
  | .letand .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _
  | .nil, _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _
  | .cons .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _
  | .matchList .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _
  | .alloc .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _
  | .get .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _
  | .set .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _
  | .len .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _
  | .listLen .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _
  | .ref .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _
  | .deref .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _
  | .assign .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _
  | .ctor .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _
  | .raise .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _
  | .tryw .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _
  | .ctorCase .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _
  | .record .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _
  | .field .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _
  | .setField .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _ => by simp [gen] at hg

/-- `vc` is sound: its formula, in `ρF`, gives `wp` of `e` for `K`, if `Q` gives `K`. -/
theorem vc_sound {S : Contracts} {Γ : List RecFun} {σ : List (Var × SVal)} {n : Nat} {e : Expr}
    {Q : SVal → Formula} {ρF : Formula.Env} {ρ : Diva.Env} {μ : Store} {K : CPost}
    (h : (vc (Γ.map (·.name)) σ n e Q).denote ρF) (hn : ρF.tmps.length = n) (hσ : Agree σ ρ ρF)
    (hσb : SBelow n σ)
    (hQ : ∀ ns s v, (Q s).denote (ρF.pushAll ns) → s.Is (ρF.pushAll ns) v → K (.val v) μ) :
    wp S Γ e K ρ μ := by
  unfold vc at h
  split at h
  case h_1 g hg =>
    have hok := gen_ok hg hσb
    obtain ⟨ns, hns, hsafe, hq⟩ := wrap_sound hok.hyps hn h
    exact gen_sound hg hn hσ hσb hns hsafe fun v hv => hQ ns g.val v hq hv
  case h_2 => exact h.elim

/-! ## The body of a function on integers -/

/-- The integer that the name `x` holds in `ρ`, or `0`. -/
def intOf (ρ : Diva.Env) (x : Var) : Int :=
  match ρ.lookup x with
  | some (.int n) => n
  | _ => 0

/-- The name `x` holds an integer in `ρ`. -/
def holdsInt (ρ : Diva.Env) (x : Var) : Bool :=
  match ρ.lookup x with
  | some (.int _) => true
  | _ => false

/-- The integer parameters `xs`: each one is its own name in the formula. -/
def params (xs : List Var) : List (Var × SVal) := xs.map fun x => (x, .int (.var x))

/-- The postcondition on an integer result: the predicate `0` holds on it. -/
def intPost : SVal → Formula
  | .int t => .app 0 [t]
  | _ => .ff

/-- The formula environment of a body that runs in `ρ`: the integers of `ρ`, and the
    postcondition `post` as the predicate `0`. -/
def bodyEnv (ρ : Diva.Env) (post : Int → Prop) : Formula.Env where
  ints := intOf ρ
  preds := fun _ ns => match ns with
    | [r] => post r
    | _ => False

/-- A name of `params xs` is in `xs`, and stands for itself. -/
theorem lookup_params {x : Var} {s : SVal} :
    ∀ {xs : List Var}, (params xs).lookup x = some s → x ∈ xs ∧ s = .int (.var x)
  | [], h => by simp [params] at h
  | y :: xs, h => by
    simp only [params, List.map_cons, List.lookup] at h
    split at h
    case h_1 hxy =>
      cases h
      have hyx : x = y := beq_iff_eq.mp hxy
      subst hyx
      exact ⟨List.mem_cons_self .., rfl⟩
    case h_2 =>
      obtain ⟨hx, hs⟩ := lookup_params h
      exact ⟨List.mem_cons_of_mem _ hx, hs⟩

theorem agree_params {ρ : Diva.Env} {post : Int → Prop} {xs : List Var}
    (hx : xs.all (holdsInt ρ) = true) : Agree (params xs) ρ (bodyEnv ρ post) := by
  intro x s h
  obtain ⟨hmem, rfl⟩ := lookup_params h
  have hint := List.all_eq_true.mp hx x hmem
  simp only [holdsInt] at hint
  split at hint
  case h_1 n hn =>
    exact ⟨.int n, hn, by simp [SVal.Is, Term.denote, bodyEnv, intOf, hn]⟩
  case h_2 => cases hint

theorem sbelow_params (xs : List Var) : SBelow 0 (params xs) := by
  intro p hp
  simp only [params, List.mem_map] at hp
  obtain ⟨x, _, rfl⟩ := hp
  trivial

/-- The body `e` of a function whose parameters `xs` hold integers in `ρ`: the formula
    of `e` for `post` on its result, simplified to `f`, gives `wp`, if `post` gives `K`.
    `diva prove` gives `f` written out, and `hf` lets the kernel compute it once. -/
theorem vc_body {S : Contracts} {Γ : List RecFun} {e : Expr} {K : CPost} {ρ : Diva.Env}
    {μ : Store} (xs : List Var) (post : Int → Prop) (f : Formula)
    (hf : simplify (vc (Γ.map (·.name)) (params xs) 0 e intPost) = f)
    (hx : xs.all (holdsInt ρ) = true) (hK : ∀ r, post r → K (.val (.int r)) μ)
    (h : f.denote (bodyEnv ρ post)) : wp S Γ e K ρ μ := by
  subst hf
  apply vc_sound ((simplify_sound _ _).mp h) rfl (agree_params hx) (sbelow_params xs)
  intro ns s v hq hs
  cases s
  case int t =>
    rw [hs]
    exact hK _ hq
  case bool => exact hq.elim
  case unit => exact hq.elim

end Diva.Vc
