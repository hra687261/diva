import Diva.Verify.Simplify
import Diva.Verify.Wp

/-!
# Proof obligations as formulas (trusted)

`vc fs σ n e Q` is a `Formula` that implies `wp S Γ e K` (`vc_sound`), where `fs` are the
names of the functions of `Γ`. It covers integers, booleans, `let`, `if`, `assert`, the
binary operators, and the calls of the functions of `Γ` on integers. On other code it
gives `ff`. `vc_body` applies it to the body of a function on integers, for `diva prove`.

`gen` gives the steps of `e` in the order of the run: a numbered integer with its fact,
or a condition. A `let`, an `if` and a call each name their value with a numbered
integer, so the formula is linear in the size of the program. A call checks the
precondition, and its result gets the postcondition.

Predicates: `0` is the postcondition of the body. `2 * i + 1` and `2 * i + 2` are the
precondition and the postcondition of the function `i` of `Γ`.
-/

namespace Diva.Vc

open Formula

/-- The value of a program expression, as a formula sees it. -/
inductive SVal where
  | int (t : Term)
  | bool (p : Formula)
  | unit
  /-- The function `i` of `Γ`, after the integer arguments `ts`. It waits for `k` more. -/
  | fn (i : Nat) (ts : List Term) (k : Nat)
  deriving Repr, Inhabited

/-- `v` is the value that `s` stands for in `ρ`. -/
def SVal.Is (ρ : Formula.Env) : SVal → Value → Prop
  | .int t, v => v = .int (t.denote ρ)
  | .bool p, v => ∃ b, v = .bool b ∧ (b = true ↔ p.denote ρ)
  | .unit, v => v = .unit
  | .fn .., _ => False

/-- Each numbered integer of `s` is one of the first `k`. -/
def SVal.Below (k : Nat) : SVal → Prop
  | .int t => t.Below k
  | .bool p => p.Below k
  | .unit => True
  | .fn _ ts _ => ∀ t ∈ ts, t.Below k

/-- One layer of the formula of an expression, in the order of the run. `wrap` puts the
    layers around the formula of what comes after the expression. For example, the call
    `f x` gives `[check (pre x), hyp (post x t0)]`, and `wrap` makes
    `pre x ∧ ∀ t0, post x t0 → P`, where `P` is the formula after the call. -/
inductive Step where
  /-- `∀ t, h → ...`: a new numbered integer `t`, with its fact `h`. -/
  | hyp (h : Formula)
  /-- `c ∧ ...`: the condition `c` must hold at this point of the run. -/
  | check (c : Formula)
  deriving Repr, Inhabited

/-- The number of numbered integers of the steps `s`. -/
def tmps : List Step → Nat
  | [] => 0
  | .hyp _ :: s => tmps s + 1
  | .check _ :: s => tmps s

/-- What `gen` gives for an expression: its steps and its value. -/
structure Gen where
  steps : List Step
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
    needs no integer. `none` for a function. -/
def nameVal (m : Nat) : SVal → Option (List Formula × SVal)
  | .int t => some ([.eq (.tmp m) t], .int (.tmp m))
  | .bool p => some ([.iff (isTrue m) p], .bool (isTrue m))
  | .unit => some ([], .unit)
  | .fn .. => none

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

/-- The step `s`, only when `q` holds: the steps of a branch of an `if`. -/
def guard (q : Formula) : Step → Step
  | .hyp h => .hyp (.imp q h)
  | .check c => .check (.imp q c)

/-- A step for each fact of `hs`. -/
def hyps (hs : List Formula) : List Step := hs.map .hyp

/-- The place of `x` in `fs`, with what `fs` gives for it. -/
def findFun : List (Var × Option Nat) → Var → Option (Nat × Option Nat)
  | [], _ => none
  | (y, o) :: fs, x =>
    if y == x then some (0, o) else (findFun fs x).map fun (i, o) => (i + 1, o)

/-- The steps and the value of `e`. `fs` has the name of each function of `Γ`, in order,
    with its number of parameters if `e` can call it. `σ` gives the value of each name in
    scope. The numbered integers of `e` start at `n`. -/
def gen (fs : List (Var × Option Nat)) (σ : List (Var × SVal)) (n : Nat) : Expr → Option Gen
  | .int k => some ⟨[], .int (.lit k)⟩
  | .bool b => some ⟨[], .bool (if b then .tt else .ff)⟩
  | .unit => some ⟨[], .unit⟩
  | .var x =>
    match findFun fs x with
    | some (i, some k) => some ⟨[], .fn i [] k⟩
    | some (_, none) => none
    | none => (σ.lookup x).map fun s => ⟨[], s⟩
  | .binop op a b => do
    let ga ← gen fs σ n a
    let gb ← gen fs σ (n + tmps ga.steps) b
    let (c, v) ← binVal op ga.val gb.val
    return ⟨ga.steps ++ (gb.steps ++ [.check c]), v⟩
  | .letin x a b =>
    -- the name of a function of `Γ` stays the name of that function
    if (findFun fs x).isSome then none else do
    let ga ← gen fs σ n a
    let m := n + tmps ga.steps
    let (hx, sx) ← nameVal m ga.val
    let gb ← gen fs ((x, sx) :: σ) (m + hx.length) b
    return ⟨ga.steps ++ (hyps hx ++ gb.steps), gb.val⟩
  | .ite c t e => do
    let gc ← gen fs σ n c
    let p ← gc.val.asBool
    let gt ← gen fs σ (n + tmps gc.steps) t
    let ge ← gen fs σ (n + tmps gc.steps + tmps gt.steps) e
    let (hv, v) ←
      joinVal (n + tmps gc.steps + tmps gt.steps + tmps ge.steps) p gt.val ge.val
    return ⟨gc.steps ++ (gt.steps.map (guard p) ++ (ge.steps.map (guard (.not p)) ++ hyps hv)),
      v⟩
  | .assert c => do
    let gc ← gen fs σ n c
    let p ← gc.val.asBool
    return ⟨gc.steps ++ [.check p], .unit⟩
  -- the call of a function of `Γ`, one argument at a time
  | .app f a => do
    let gf ← gen fs σ n f
    let ga ← gen fs σ (n + tmps gf.steps) a
    let m := n + tmps gf.steps + tmps ga.steps
    match gf.val, ga.val with
    | .fn i ts 1, .int t =>
      some ⟨gf.steps ++ (ga.steps ++ [.check (.app (2 * i + 1) (ts ++ [t])),
        .hyp (.app (2 * i + 2) (ts ++ [t, .tmp m]))]), .int (.tmp m)⟩
    | .fn i ts (k + 2), .int t => some ⟨gf.steps ++ ga.steps, .fn i (ts ++ [t]) (k + 1)⟩
    | _, _ => none
  | _ => none

/-- `p` after the steps `s`: a `∀` for each numbered integer, and a `∧` for each
    condition. -/
def wrap : List Step → Formula → Formula
  | [], p => p
  | .hyp h :: s, p => .allTmp h (wrap s p)
  | .check c :: s, p => .and c (wrap s p)

/-- The proof obligation of `e` for the postcondition `Q`: `e` runs without failure, and
    `Q` holds for its value. `ff` if `gen` doesn't cover `e`. -/
def vc (fs : List (Var × Option Nat)) (σ : List (Var × SVal)) (n : Nat) (e : Expr)
    (Q : SVal → Formula) : Formula :=
  match gen fs σ n e with
  | some g => wrap g.steps (Q g.val)
  | none => .ff

/-! ## Soundness -/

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

/-- `c` is the value or the function that `s` stands for in `ρ`. -/
def SVal.Of (Γ : List RecFun) (ρ : Formula.Env) (s : SVal) (c : Callee) : Prop :=
  match s with
  | .fn i ts k => ∃ g, Γ[i]? = some g ∧ calleeFn c = some g ∧ calleeLeft c = k ∧
      calleeArgs c = ts.map fun t => .int (t.denote ρ)
  | _ => ∃ v, c = .val v ∧ s.Is ρ v

/-- The names of `σ` have the values that `σ` gives them, in `ρ` and `ρF`. -/
def Agree (σ : List (Var × SVal)) (ρ : Diva.Env) (ρF : Formula.Env) : Prop :=
  ∀ x s, σ.lookup x = some s → ∃ v, ρ.lookup x = some v ∧ s.Is ρF v

/-- Each value of `σ` only reads the first `k` numbered integers. -/
def SBelow (k : Nat) (σ : List (Var × SVal)) : Prop := ∀ p ∈ σ, p.2.Below k

/-- The names of `fs` are those of `Γ`, and each function that `fs` says can be called
    has its number of parameters, and its closure in `ρ`. -/
def FunsOk (ρ : Diva.Env) : List RecFun → List (Var × Option Nat) → Prop
  | [], [] => True
  | g :: Γ, (x, o) :: fs => x = g.name ∧
      (match o with
       | some k => k = g.rest.length + 1 ∧ ρ.lookup x = some g.clos
       | none => True) ∧
      FunsOk ρ Γ fs
  | _, _ => False

/-- The predicates `2 * i + 1` and `2 * i + 2` of `ρ` give the contract of the function
    `i` of `Γ`: the first one implies the precondition. The postcondition gives an integer
    result, and the second predicate on the arguments then the result. -/
def Links (Γ : List RecFun) (ρ : Formula.Env) : Prop :=
  ∀ i g, Γ[i]? = some g →
    (∀ ns μ, ρ.preds (2 * i + 1) ns → g.spec.pre (ns.map .int) μ) ∧
    (∀ ns μ v μ', ρ.preds (2 * i + 1) ns → g.spec.post (ns.map .int) μ v μ' →
      ∃ r, v = .int r ∧ ρ.preds (2 * i + 2) (ns ++ [r]))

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

/-! ### Numbered integers added at the end -/

theorem pushAll_nil (ρ : Formula.Env) : ρ.pushAll [] = ρ := by
  simp [Formula.Env.pushAll]

theorem pushAll_append (ρ : Formula.Env) (a b : List Value) :
    (ρ.pushAll a).pushAll b = ρ.pushAll (a ++ b) := by
  simp [Formula.Env.pushAll, List.append_assoc]

theorem push_pushAll (ρ : Formula.Env) (n : Int) (ns : List Value) :
    (ρ.push n).pushAll ns = ρ.pushAll (.int n :: ns) := by
  simp [Formula.Env.push, pushAll_append]

theorem length_pushAll (ρ : Formula.Env) (ns : List Value) :
    (ρ.pushAll ns).tmps.length = ρ.tmps.length + ns.length := by
  simp [Formula.Env.pushAll]

theorem length_push (ρ : Formula.Env) (n : Int) :
    (ρ.push n).tmps.length = ρ.tmps.length + 1 := by
  simp [Formula.Env.push, length_pushAll]

theorem SVal.Below.mono {k l : Nat} (hkl : k ≤ l) : ∀ {s : SVal}, s.Below k → s.Below l
  | .int _, h => Term.Below.mono hkl h
  | .bool _, h => Formula.Below.mono hkl h
  | .unit, _ => trivial
  | .fn .., h => fun t ht => (h t ht).mono hkl

/-- The terms `ts` keep their values when numbered integers come after. -/
theorem map_denote_pushAll {ρ : Formula.Env} (ns : List Value) {ts : List Term}
    (h : ∀ t ∈ ts, t.Below ρ.tmps.length) :
    ts.map (·.denote (ρ.pushAll ns)) = ts.map (·.denote ρ) :=
  List.map_congr_left fun t ht => Term.denote_pushAll ρ ns (h t ht)

theorem SVal.is_pushAll {ρ : Formula.Env} (ns : List Value) {v : Value} :
    ∀ {s : SVal}, s.Below ρ.tmps.length → (s.Is (ρ.pushAll ns) v ↔ s.Is ρ v)
  | .int _, h => by simp only [SVal.Is, Term.denote_pushAll ρ ns h]
  | .bool _, h => by simp only [SVal.Is, Formula.denote_pushAll ns ρ h]
  | .unit, _ => Iff.rfl
  | .fn .., _ => Iff.rfl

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
    (h : Agree σ ρ ρF) (hσ : SBelow ρF.tmps.length σ) (ns : List Value) :
    Agree σ ρ (ρF.pushAll ns) := by
  intro x s hs
  obtain ⟨v, hv, his⟩ := h x s hs
  obtain ⟨y, hy⟩ := lookup_mem hs
  exact ⟨v, hv, (SVal.is_pushAll ns (hσ _ hy)).mpr his⟩

/-- `Links` reads only the predicates, which `pushAll` keeps. -/
theorem Links.pushAll {Γ : List RecFun} {ρ : Formula.Env} (h : Links Γ ρ) (ns : List Value) :
    Links Γ (ρ.pushAll ns) := h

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
  | .int _, h | .bool _, h | .unit, h => ⟨v, rfl, h⟩
  | .fn .., h => h.elim

/-- What a value that isn't a function stands for. -/
theorem SVal.of_not_fn {Γ : List RecFun} {ρ : Formula.Env} {c : Callee} {s : SVal}
    (h : s.Of Γ ρ c) (hs : ∀ i ts k, s ≠ .fn i ts k) : ∃ v, c = .val v ∧ s.Is ρ v := by
  cases s with
  | fn i ts k => exact (hs i ts k rfl).elim
  | int _ | bool _ | unit => exact h

theorem binVal_not_fn {op : BinOp} {a b : SVal} {x : Formula × SVal}
    (h : binVal op a b = some x) : (∀ i ts k, a ≠ .fn i ts k) ∧ ∀ i ts k, b ≠ .fn i ts k := by
  constructor
  · rintro i ts k rfl
    cases op <;> cases b <;> simp [binVal] at h
  · rintro i ts k rfl
    cases op <;> cases a <;> simp [binVal] at h

theorem joinVal_not_fn {m : Nat} {p : Formula} {a b : SVal} {x : List Formula × SVal}
    (h : joinVal m p a b = some x) : (∀ i ts k, a ≠ .fn i ts k) ∧ ∀ i ts k, b ≠ .fn i ts k := by
  constructor
  · rintro i ts k rfl
    simp [joinVal] at h
  · rintro i ts k rfl
    cases a <;> simp [joinVal] at h

theorem nameVal_not_fn {m : Nat} {s : SVal} {x : List Formula × SVal}
    (h : nameVal m s = some x) : ∀ i ts k, s ≠ .fn i ts k := by
  rintro i ts k rfl
  simp [nameVal] at h

/-! ### The functions of `Γ` -/

/-- A function of `fs` that can be called is the first function of `Γ` with its name. -/
theorem findFun_some {ρ : Diva.Env} {x : Var} :
    ∀ {Γ : List RecFun} {fs : List (Var × Option Nat)} {i k : Nat}, FunsOk ρ Γ fs →
      findFun fs x = some (i, some k) →
      ∃ g, Γ[i]? = some g ∧ Γ.find? (·.name == x) = some g ∧ k = g.rest.length + 1 ∧
        ρ.lookup x = some g.clos
  | [], [], _, _, _, h => by simp [findFun] at h
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => h.elim
  | g :: Γ, (y, o) :: fs, i, k, ⟨hy, ho, hfs⟩, h => by
    subst hy
    simp only [findFun] at h
    split at h
    case isTrue hx =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hk, hl⟩ := ho
      exact ⟨g, rfl, by simp [hx], hk, by rw [← beq_iff_eq.mp hx]; exact hl⟩
    case isFalse hx =>
      simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
      obtain ⟨j, o', hj, rfl, rfl⟩ := h
      obtain ⟨g', hg', hf, hk, hl⟩ := findFun_some hfs hj
      exact ⟨g', hg', by simp [hx, hf], hk, hl⟩

/-- A name that isn't in `fs` isn't the name of a function of `Γ`. -/
theorem findFun_none {ρ : Diva.Env} {x : Var} :
    ∀ {Γ : List RecFun} {fs : List (Var × Option Nat)}, FunsOk ρ Γ fs →
      findFun fs x = none → Γ.find? (·.name == x) = none
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim
  | g :: Γ, (y, o) :: fs, ⟨hy, _, hfs⟩, h => by
    subst hy
    simp only [findFun] at h
    split at h
    case isTrue => cases h
    case isFalse hx =>
      simp only [Option.map_eq_none_iff] at h
      simp [hx, findFun_none hfs h]

/-- A name that isn't in `fs`, in front of `ρ`, leaves the functions of `Γ` as they are. -/
theorem FunsOk.cons {ρ : Diva.Env} {x : Var} {v : Value} :
    ∀ {Γ : List RecFun} {fs : List (Var × Option Nat)}, FunsOk ρ Γ fs →
      findFun fs x = none → FunsOk ((x, v) :: ρ) Γ fs
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim
  | g :: Γ, (y, o) :: fs, ⟨hy, ho, hfs⟩, h => by
    simp only [findFun] at h
    split at h
    case isTrue => cases h
    case isFalse hx =>
      simp only [Option.map_eq_none_iff] at h
      refine ⟨hy, ?_, FunsOk.cons hfs h⟩
      cases o with
      | none => trivial
      | some k =>
        have hxy : (y == x) = false := by simpa using hx
        obtain ⟨hk, hl⟩ := ho
        exact ⟨hk, by simp only [List.lookup, hxy]; exact hl⟩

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

theorem tmps_hyps (hs : List Formula) : tmps (hyps hs) = hs.length := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    simp only [hyps, List.map_cons, tmps, List.length_cons] at *
    rw [ih]

/-- The steps of the branch taken: `q` holds, so each guarded step is the step. -/
theorem wrap_guard_true {q p : Formula} :
    ∀ {s : List Step} {ρ : Formula.Env}, q.Below ρ.tmps.length → q.denote ρ →
      (wrap (s.map (guard q)) p).denote ρ → (wrap s p).denote ρ
  | [], _, _, _, h => h
  | .hyp _ :: s, ρ, hb, hq, h => fun n hn => by
    have hq' : q.denote (ρ.push n) := (Formula.denote_pushAll [.int n] ρ hb).mpr hq
    exact wrap_guard_true (by rw [length_push]; exact hb.mono (Nat.le_succ _)) hq'
      (h n fun _ => hn)
  | .check _ :: s, ρ, hb, hq, ⟨hc, h⟩ => ⟨hc hq, wrap_guard_true hb hq h⟩

/-- The steps of the branch not taken: `q` doesn't hold, so each guarded step holds. -/
theorem wrap_guard_false {q p : Formula} :
    ∀ {s : List Step} {ρ : Formula.Env}, q.Below ρ.tmps.length → ¬ q.denote ρ →
      (wrap (s.map (guard q)) p).denote ρ →
      ∃ ns, ns.length = tmps s ∧ p.denote (ρ.pushAll ns)
  | [], ρ, _, _, h => ⟨[], rfl, by rw [pushAll_nil]; exact h⟩
  | .hyp _ :: s, ρ, hb, hq, h => by
    have hq' : ¬ q.denote (ρ.push 0) := fun h' => hq ((Formula.denote_pushAll [.int 0] ρ hb).mp h')
    obtain ⟨ns, hns, hp⟩ := wrap_guard_false (by rw [length_push]; exact hb.mono (Nat.le_succ _))
      hq' (h 0 fun h' => (hq' h').elim)
    exact ⟨.int 0 :: ns, by simp [tmps, hns], by rw [← push_pushAll]; exact hp⟩
  | .check _ :: s, ρ, hb, hq, ⟨_, h⟩ => by
    obtain ⟨ns, hns, hp⟩ := wrap_guard_false (s := s) hb hq h
    exact ⟨ns, by simp [tmps, hns], hp⟩

/-- Integers for the facts `hs` give `p` after them. -/
theorem wrap_hyps {p : Formula} :
    ∀ {hs : List Formula} {ρ : Formula.Env} {ns : List Int},
      (wrap (hyps hs) p).denote ρ → HypsHold hs ρ ns → p.denote (ρ.pushAll (ns.map .int))
  | [], ρ, [], h, _ => by rw [List.map_nil, pushAll_nil]; exact h
  | _ :: _, ρ, n :: ns, h, ⟨hn, hns⟩ => by
    rw [List.map_cons, ← push_pushAll]
    exact wrap_hyps (h n hn) hns
  | [], _, _ :: _, _, hh | _ :: _, _, [], _, hh => hh.elim

theorem HypsHold.length : ∀ {hs : List Formula} {ρ : Formula.Env} {ns : List Int},
    HypsHold hs ρ ns → ns.length = hs.length
  | [], _, [], _ => rfl
  | _ :: _, _, _ :: _, ⟨_, h⟩ => by simp [HypsHold.length h]

/-- Facts that some integers make true have integers. -/
theorem HypsOk.hold : ∀ {hs : List Formula} {k : Nat} {ρ : Formula.Env},
    HypsOk k hs → ρ.tmps.length = k → ∃ ns, HypsHold hs ρ ns
  | [], _, _, _, _ => ⟨[], trivial⟩
  | _ :: _, k, ρ, ⟨_, hsat, hok⟩, hk => by
    obtain ⟨n, hn⟩ := hsat ρ hk
    obtain ⟨ns, hns⟩ := HypsOk.hold (k := k + 1) (ρ := ρ.push n) hok (by rw [length_push, hk])
    exact ⟨n :: ns, hn, hns⟩

/-! ### The facts of `nameVal`, `joinVal` and `binVal` -/

theorem tmp_push (ρ : Formula.Env) (n : Int) :
    (Term.tmp ρ.tmps.length).denote (ρ.push n) = n := by
  simp [Term.denote, Formula.Env.push, Formula.Env.pushAll, toInt]

/-- `tmp_push`, with `push` unfolded. -/
theorem tmp_pushAll (ρ : Formula.Env) (n : Int) :
    (Term.tmp ρ.tmps.length).denote (ρ.pushAll [.int n]) = n :=
  tmp_push ρ n

theorem isTrue_push (ρ : Formula.Env) (n : Int) :
    (isTrue ρ.tmps.length).denote (ρ.push n) ↔ n ≠ 0 := by
  show ¬ (Term.tmp _).denote (ρ.push n) = (Term.lit 0).denote (ρ.push n) ↔ _
  rw [tmp_push]
  rfl

/-- `true` stands for `1`, `false` for `0`. -/
def ofBool (b : Prop) [Decidable b] : Int := if b then 1 else 0

theorem nameVal_ok {m : Nat} {s : SVal} {hx : List Formula} {sx : SVal}
    (h : nameVal m s = some (hx, sx)) (hs : s.Below m) :
    HypsOk m hx ∧ sx.Below (m + hx.length) := by
  cases s with
  | int t =>
    simp only [nameVal, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨⟨⟨Nat.lt_succ_self m, hs.mono (Nat.le_succ m)⟩, ?_, trivial⟩, Nat.lt_succ_self m⟩
    intro ρ hρ
    refine ⟨t.denote ρ, ?_⟩
    subst hρ
    simp only [Formula.denote, tmp_push]
    exact (Term.denote_pushAll ρ _ hs).symm
  | bool p =>
    simp only [nameVal, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨⟨⟨⟨Nat.lt_succ_self m, trivial⟩, hs.mono (Nat.le_succ m)⟩, ?_, trivial⟩,
      ⟨Nat.lt_succ_self m, trivial⟩⟩
    intro ρ hρ
    subst hρ
    classical
    refine ⟨ofBool (p.denote ρ), ?_⟩
    simp only [Formula.denote, Formula.denote_pushAll _ ρ hs, Formula.Env.push] at *
    rw [show (isTrue ρ.tmps.length).denote (ρ.pushAll [.int (ofBool (p.denote ρ))]) ↔ _ from
      isTrue_push ρ _]
    by_cases hp : p.denote ρ <;> simp [ofBool, hp]
  | unit =>
    simp only [nameVal, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨trivial, trivial⟩
  | fn => simp [nameVal] at h

theorem nameVal_sound {ρ : Formula.Env} {s : SVal} {v : Value} {hx : List Formula}
    {sx : SVal} {ns : List Int} (h : nameVal ρ.tmps.length s = some (hx, sx))
    (hs : s.Below ρ.tmps.length) (hh : HypsHold hx ρ ns)
    (hv : s.Is ρ v) : sx.Is (ρ.pushAll (ns.map .int)) v := by
  cases s with
  | int t =>
    simp only [nameVal, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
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
    show v = .int ((Term.tmp ρ.tmps.length).denote (ρ.pushAll [.int n]))
    rw [show (Term.tmp ρ.tmps.length).denote (ρ.pushAll [.int n]) = n from tmp_push ρ n, hn]
    exact hv
  | bool p =>
    simp only [nameVal, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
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
    simp only [nameVal, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases ns with
    | nil => rw [List.map_nil, pushAll_nil]; exact hv
    | cons _ _ => exact hh.elim
  | fn => exact hv.elim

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
    | bool _ | unit | fn => simp [joinVal] at h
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
    | int _ | unit | fn => simp [joinVal] at h
  | unit =>
    cases b with
    | unit =>
      simp only [joinVal, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨trivial, trivial⟩
    | int _ | bool _ | fn => simp [joinVal] at h
  | fn => simp [joinVal] at h

theorem joinVal_sound {ρ : Formula.Env} {p : Formula} {a b : SVal} {hv : List Formula}
    {s : SVal} {ns : List Int}
    (h : joinVal ρ.tmps.length p a b = some (hv, s)) (hp : p.Below ρ.tmps.length)
    (ha : a.Below ρ.tmps.length) (hb : b.Below ρ.tmps.length) (hh : HypsHold hv ρ ns) :
    ∀ v, (p.denote ρ → a.Is ρ v → s.Is (ρ.pushAll (ns.map .int)) v) ∧
      (¬ p.denote ρ → b.Is ρ v → s.Is (ρ.pushAll (ns.map .int)) v) := by
  intro v
  cases a with
  | int a =>
    cases b with
    | int b =>
      simp only [joinVal, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨n, rfl, hf⟩ := hh.single
      simp only [Formula.denote, Formula.Env.push, Formula.denote_pushAll _ ρ hp] at hf
      have ht : (Term.tmp ρ.tmps.length).denote (ρ.pushAll [.int n]) = n := tmp_push ρ n
      rw [ht, Term.denote_pushAll ρ _ ha, Term.denote_pushAll ρ _ hb] at hf
      simp only [SVal.Is, List.map_cons, List.map_nil, ht]
      exact ⟨fun hpd hva => hva.trans (by rw [hf.1 hpd]),
        fun hpd hvb => hvb.trans (by rw [hf.2 hpd])⟩
    | bool _ | unit | fn => simp [joinVal] at h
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
    | int _ | unit | fn => simp [joinVal] at h
  | unit =>
    cases b with
    | unit =>
      simp only [joinVal, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases ns with
      | nil => rw [List.map_nil, pushAll_nil]; exact ⟨fun _ hv => hv, fun _ hv => hv⟩
      | cons _ _ => exact hh.elim
    | int _ | bool _ | fn => simp [joinVal] at h
  | fn => simp [joinVal] at h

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
    | bool _ | unit | fn => cases op <;> simp [binVal] at h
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
    | int _ | unit | fn => cases op <;> simp [binVal] at h
  | unit =>
    cases b with
    | unit =>
      simp only [SVal.Is] at ha hb
      subst ha hb
      cases op <;> simp only [binVal, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
        obtain ⟨rfl, rfl⟩ := h <;> simp_all [SVal.Is, Formula.denote, BinOp.denote]
    | int _ | bool _ | fn => cases op <;> simp [binVal] at h
  | fn => exact ha.elim

/-! ### `gen` -/

theorem asBool_some {s : SVal} {p : Formula} (h : s.asBool = some p) : s = .bool p := by
  cases s with
  | bool q =>
    simp only [SVal.asBool, Option.some.injEq] at h
    rw [h]
  | int _ | unit | fn => simp [SVal.asBool] at h

/-- The value that `gen` gives reads only the numbered integers before it. -/
theorem gen_ok {fs : List (Var × Option Nat)} :
    ∀ {e : Expr} {σ : List (Var × SVal)} {n : Nat} {g : Gen},
      gen fs σ n e = some g → SBelow n σ → g.val.Below (n + tmps g.steps)
  | .int _, _, _, _, hg, _ => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    trivial
  | .bool b, _, _, _, hg, _ => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    cases b <;> trivial
  | .unit, _, _, _, hg, _ => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    trivial
  | .var x, σ, n, g, hg, hσ => by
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
  | .binop op a b, σ, n, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, gb, hgb, ⟨c, v⟩, hbv, rfl⟩ := hg
    have oka := gen_ok hga hσ
    have okb := gen_ok hgb (hσ.mono (Nat.le_add_right _ _))
    have hv := (binVal_ok hbv (oka.mono (by omega)) okb).2
    simp only [tmps_append, tmps]
    exact hv.mono (by omega)
  | .letin x a b, σ, n, g, hg, hσ => by
    simp only [gen] at hg
    split at hg
    case isTrue => cases hg
    case isFalse =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hg
      obtain ⟨ga, hga, ⟨hx, sx⟩, hnv, gb, hgb, rfl⟩ := hg
      have oka := gen_ok hga hσ
      obtain ⟨_, hxb⟩ := nameVal_ok hnv oka
      have okb := gen_ok hgb (SBelow.cons hxb (hσ.mono (by omega)))
      simp only [tmps_append, tmps_hyps]
      exact okb.mono (by have : (hx, sx).1.length = hx.length := rfl; omega)
  | .ite c t e, σ, n, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gc, hgc, p, hp, gt, hgt, ge, hge, ⟨hv, v⟩, hj, rfl⟩ := hg
    have okc := gen_ok hgc hσ
    have okt := gen_ok hgt (hσ.mono (by omega))
    have oke := gen_ok hge (hσ.mono (by omega))
    have hpb : p.Below (n + tmps gc.steps) := by
      rw [asBool_some hp] at okc
      exact okc
    obtain ⟨_, hvb⟩ := joinVal_ok hj (hpb.mono (by omega)) (okt.mono (by omega)) oke
    simp only [tmps_append, tmps_guard, tmps_hyps]
    exact hvb.mono (by omega)
  | .assert c, σ, n, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gc, hgc, p, hp, rfl⟩ := hg
    trivial
  | .app f a, σ, n, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨gf, hgf, ga, hga, hg⟩ := hg
    have okf := gen_ok hgf hσ
    have oka := gen_ok hga (hσ.mono (Nat.le_add_right _ _))
    split at hg
    case h_1 i ts t hf ha =>
      simp only [Option.some.injEq] at hg
      subst hg
      simp only [tmps_append, tmps]
      show Term.Below _ (.tmp _)
      simp only [Term.Below]
      omega
    case h_2 i ts k t hf ha =>
      simp only [Option.some.injEq] at hg
      subst hg
      rw [hf] at okf
      rw [ha] at oka
      simp only [SVal.Below] at oka
      simp only [tmps_append]
      intro u hu
      simp only [List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact (okf u hu).mono (by omega)
      · exact oka.mono (by omega)
    case h_3 => cases hg
  | .lam .., _, _, _, hg, _ | .letrec .., _, _, _, hg, _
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

/-- `gen` is sound: if `P` holds after the steps of `e` in `ρF`, and `P` with the value of
    `e` gives `K`, then `wp` of `e` holds for `K`. -/
theorem gen_sound {S : Contracts} {Γ : List RecFun} {fs : List (Var × Option Nat)} :
    ∀ {e : Expr} {σ : List (Var × SVal)} {n : Nat} {g : Gen}, gen fs σ n e = some g →
    ∀ {ρF : Formula.Env} {ρ : Diva.Env} {μ : Store} {K : CPost} {P : Formula},
      FunsOk ρ Γ fs → Links Γ ρF → ρF.tmps.length = n → Agree σ ρ ρF → SBelow n σ →
      (wrap g.steps P).denote ρF →
      (∀ ns c μ', ns.length = tmps g.steps → P.denote (ρF.pushAll ns) →
        g.val.Of Γ (ρF.pushAll ns) c → K c μ') →
      wp S Γ e K ρ μ
  | .int k, _, _, _, hg, ρF, _, μ, _, _, _, _, _, _, _, hw, hK => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    simp only [wp]
    exact hK [] _ μ rfl (by rw [pushAll_nil]; exact hw) (SVal.of_val rfl)
  | .bool b, _, _, _, hg, ρF, _, μ, _, _, _, _, _, _, _, hw, hK => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    simp only [wp]
    exact hK [] _ μ rfl (by rw [pushAll_nil]; exact hw)
      (SVal.of_val ⟨b, rfl, by cases b <;> simp [Formula.denote]⟩)
  | .unit, _, _, _, hg, ρF, _, μ, _, _, _, _, _, _, _, hw, hK => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    simp only [wp]
    exact hK [] _ μ rfl (by rw [pushAll_nil]; exact hw) (SVal.of_val rfl)
  | .var x, σ, n, g, hg, ρF, ρ, μ, K, P, hfs, _, _, hag, _, hw, hK => by
    simp only [gen] at hg
    split at hg
    case h_1 i k hx =>
      simp only [Option.some.injEq] at hg
      subst hg
      obtain ⟨g', hi, hfind, hk, hl⟩ := findFun_some hfs hx
      simp only [wp, hfind]
      exact ⟨hl, hK [] (.start g') μ rfl (by rw [pushAll_nil]; exact hw)
        ⟨g', hi, rfl, hk.symm, rfl⟩⟩
    case h_2 => cases hg
    case h_3 hx =>
      simp only [Option.map_eq_some_iff] at hg
      obtain ⟨s, hs, rfl⟩ := hg
      obtain ⟨v, hv, his⟩ := hag x s hs
      simp only [wp, findFun_none hfs hx]
      exact ⟨v, hv, hK [] (.val v) μ rfl (by rw [pushAll_nil]; exact hw)
        (SVal.of_val (by rw [pushAll_nil]; exact his))⟩
  | .binop op a b, σ, n, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, gb, hgb, ⟨c, sv⟩, hbv, rfl⟩ := hg
    have oka := gen_ok hga hσ
    obtain ⟨hna, hnb⟩ := binVal_not_fn hbv
    simp only [wrap_append] at hw
    simp only [wp]
    refine gen_sound hga hfs hL hn hag hσ hw fun na ca μ₁ hla hwa hca => ?_
    obtain ⟨va, rfl, hva⟩ := SVal.of_not_fn hca hna
    have hl1 : (ρF.pushAll na).tmps.length = n + tmps ga.steps := by
      rw [length_pushAll, hn, hla]
    refine gen_sound hgb hfs (hL.pushAll na) hl1 (hag.pushAll (by rw [hn]; exact hσ) na)
      (hσ.mono (Nat.le_add_right _ _)) hwa fun nb cb μ₂ hlb hwb hcb => ?_
    obtain ⟨vb, rfl, hvb⟩ := SVal.of_not_fn hcb hnb
    obtain ⟨hc, hP⟩ := hwb
    have hva' := (SVal.is_pushAll nb (by rw [hl1]; exact oka)).mpr hva
    obtain ⟨v, hv, hsv⟩ := binVal_sound hbv hva' hvb hc
    simp only [wrap] at hP
    rw [pushAll_append] at hP hsv
    exact ⟨v, hv, hK (na ++ nb) (.val v) μ₂ (by simp [tmps_append, tmps, hla, hlb]) hP
      (SVal.of_val hsv)⟩
  | .letin x a b, σ, n, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hw, hK => by
    simp only [gen] at hg
    split at hg
    case isTrue => cases hg
    case isFalse hx =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hg
      obtain ⟨ga, hga, ⟨hxs, sx⟩, hnv, gb, hgb, rfl⟩ := hg
      have hx' : findFun fs x = none := by simpa using hx
      have oka := gen_ok hga hσ
      obtain ⟨hxok, hxb⟩ := nameVal_ok hnv oka
      simp only [wrap_append] at hw
      simp only [wp]
      refine gen_sound hga hfs hL hn hag hσ hw fun na ca μ₁ hla hwa hca => ?_
      obtain ⟨va, rfl, hva⟩ := SVal.of_not_fn hca (nameVal_not_fn hnv)
      have hl1 : (ρF.pushAll na).tmps.length = n + tmps ga.steps := by
        rw [length_pushAll, hn, hla]
      obtain ⟨nx, hnx⟩ := hxok.hold hl1
      have hwx := wrap_hyps hwa hnx
      rw [← hl1] at hnv
      have hsx := nameVal_sound hnv (by rw [hl1]; exact oka) hnx hva
      have hl2 : ((ρF.pushAll na).pushAll (nx.map .int)).tmps.length = n + tmps ga.steps + hxs.length := by
        rw [length_pushAll, hl1, List.length_map, hnx.length]
      have hag' : Agree σ ρ ((ρF.pushAll na).pushAll (nx.map .int)) := by
        rw [pushAll_append]
        exact hag.pushAll (by rw [hn]; exact hσ) _
      refine gen_sound hgb (hfs.cons hx') ((hL.pushAll na).pushAll (nx.map .int)) hl2 (hag'.cons hsx)
        (SBelow.cons hxb (hσ.mono (by omega))) hwx fun nb cb μ₂ hlb hwb hcb => ?_
      rw [pushAll_append, pushAll_append] at hwb hcb
      exact hK (na ++ (nx.map .int ++ nb)) cb μ₂
        (by simp [tmps_append, tmps_hyps, hla, hlb, hnx.length]) (by simpa using hwb)
        (by simpa using hcb)
  | .ite c t e, σ, n, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gc, hgc, p, hp, gt, hgt, ge, hge, ⟨hv, sv⟩, hj, rfl⟩ := hg
    have hcv := asBool_some hp
    have okc := gen_ok hgc hσ
    have okt := gen_ok hgt (hσ.mono (by omega))
    have oke := gen_ok hge (hσ.mono (by omega))
    have hpb : p.Below (n + tmps gc.steps) := by
      rw [hcv] at okc
      exact okc
    obtain ⟨hta, hea⟩ := joinVal_not_fn hj
    obtain ⟨hvok, _⟩ := joinVal_ok hj (hpb.mono (by omega)) (okt.mono (by omega)) oke
    simp only [wrap_append] at hw
    simp only [wp]
    refine gen_sound hgc hfs hL hn hag hσ hw fun nc cc μ₁ hlc hwc hcc => ?_
    rw [hcv] at hcc
    obtain ⟨_, rfl, b, rfl, hb⟩ := hcc
    have hl1 : (ρF.pushAll nc).tmps.length = n + tmps gc.steps := by
      rw [length_pushAll, hn, hlc]
    have hp1 : p.Below (ρF.pushAll nc).tmps.length := by rw [hl1]; exact hpb
    have hag1 := hag.pushAll (by rw [hn]; exact hσ) nc
    -- after the branch taken: the numbered integer of the `if`, and its fact
    have join : ∀ (ns : List Value) (v : Value) (μ' : Store),
        ns.length = tmps gt.steps + tmps ge.steps →
        (wrap (hyps hv) P).denote ((ρF.pushAll nc).pushAll ns) →
        (∀ nv, HypsHold hv ((ρF.pushAll nc).pushAll ns) nv →
          sv.Is (((ρF.pushAll nc).pushAll ns).pushAll (nv.map .int)) v) → K (.val v) μ' := by
      intro ns v μ' hl hw3 hs
      have hl3 : ((ρF.pushAll nc).pushAll ns).tmps.length =
          n + tmps gc.steps + tmps gt.steps + tmps ge.steps := by
        rw [length_pushAll, hl1, hl]
        omega
      obtain ⟨nv, hnv⟩ := hvok.hold hl3
      have hP := wrap_hyps hw3 hnv
      have hs' := hs nv hnv
      rw [pushAll_append, pushAll_append] at hP hs'
      exact hK (nc ++ (ns ++ nv.map .int)) (.val v) μ'
        (by simp [tmps_append, tmps_guard, tmps_hyps, hlc, hl, hnv.length]; omega) hP
        (SVal.of_val hs')
    refine ⟨rfl, fun hbt => ?_, fun hbf => ?_⟩
    · obtain rfl : b = true := by cases hbt; rfl
      have hpd : p.denote (ρF.pushAll nc) := hb.mp rfl
      have hwt := wrap_guard_true hp1 hpd hwc
      refine gen_sound hgt hfs (hL.pushAll nc) hl1 hag1 (hσ.mono (by omega)) hwt
        fun nt ct μ₂ hlt hwt' hct => ?_
      obtain ⟨vt, rfl, hvt⟩ := SVal.of_not_fn hct hta
      have hl2 : ((ρF.pushAll nc).pushAll nt).tmps.length =
          n + tmps gc.steps + tmps gt.steps := by
        rw [length_pushAll, hl1, hlt]
      have hnp : ¬ (Formula.not p).denote ((ρF.pushAll nc).pushAll nt) := fun h =>
        h ((Formula.denote_pushAll nt _ hp1).mpr hpd)
      obtain ⟨ne, hle, hwe⟩ := wrap_guard_false
        (show (Formula.not p).Below _ by rw [hl2]; exact hpb.mono (by omega)) hnp hwt'
      have hl3 : (((ρF.pushAll nc).pushAll nt).pushAll ne).tmps.length =
          n + tmps gc.steps + tmps gt.steps + tmps ge.steps := by
        rw [length_pushAll, hl2, hle]
      rw [pushAll_append] at hwe hl3
      refine join (nt ++ ne) vt μ₂ (by simp [hlt, hle]) hwe fun nv hnv => ?_
      rw [← hl3] at hj
      refine ((joinVal_sound hj (by rw [hl3]; exact hpb.mono (by omega))
        (by rw [hl3]; exact okt.mono (by omega)) (by rw [hl3]; exact oke) hnv) vt).1 ?_ ?_
      · exact (Formula.denote_pushAll _ _ hp1).mpr hpd
      · rw [← pushAll_append]
        exact (SVal.is_pushAll ne (by rw [hl2]; exact okt)).mpr hvt
    · obtain rfl : b = false := by cases hbf; rfl
      have hpd : ¬ p.denote (ρF.pushAll nc) := fun h => by simpa using hb.mpr h
      obtain ⟨nt, hlt, hwt⟩ := wrap_guard_false hp1 hpd hwc
      have hl2 : ((ρF.pushAll nc).pushAll nt).tmps.length =
          n + tmps gc.steps + tmps gt.steps := by
        rw [length_pushAll, hl1, hlt]
      have hnp : (Formula.not p).denote ((ρF.pushAll nc).pushAll nt) := fun h =>
        hpd ((Formula.denote_pushAll nt _ hp1).mp h)
      have hwe := wrap_guard_true
        (show (Formula.not p).Below _ by rw [hl2]; exact hpb.mono (by omega)) hnp hwt
      refine gen_sound hge hfs ((hL.pushAll nc).pushAll nt) hl2 (hag1.pushAll (by rw [hl1]; exact hσ.mono (by omega)) nt)
        (hσ.mono (by omega)) hwe fun ne ce μ₂ hle hwe' hce => ?_
      obtain ⟨ve, rfl, hve⟩ := SVal.of_not_fn hce hea
      have hl3 : (((ρF.pushAll nc).pushAll nt).pushAll ne).tmps.length =
          n + tmps gc.steps + tmps gt.steps + tmps ge.steps := by
        rw [length_pushAll, hl2, hle]
      rw [pushAll_append] at hwe' hl3
      refine join (nt ++ ne) ve μ₂ (by simp [hlt, hle]) hwe' fun nv hnv => ?_
      rw [← hl3] at hj
      refine ((joinVal_sound hj (by rw [hl3]; exact hpb.mono (by omega))
        (by rw [hl3]; exact okt.mono (by omega)) (by rw [hl3]; exact oke) hnv) ve).2 ?_
        (by rw [← pushAll_append]; exact hve)
      exact fun h => hpd ((Formula.denote_pushAll _ _ hp1).mp h)
  | .assert c, σ, n, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gc, hgc, p, hp, rfl⟩ := hg
    have hcv := asBool_some hp
    simp only [wrap_append] at hw
    by_cases hc : c = .bool false
    · subst hc
      simp only [gen, Option.some.injEq] at hgc
      subst hgc
      simp only [Bool.false_eq_true, ↓reduceIte, SVal.bool.injEq] at hcv
      subst hcv
      exact hw.1.elim
    · rw [wp_assert hc]
      refine gen_sound hgc hfs hL hn hag hσ hw fun nc cc μ₁ hlc hwc hcc => ?_
      rw [hcv] at hcc
      obtain ⟨_, rfl, b, rfl, hb⟩ := hcc
      obtain ⟨hpd, hP⟩ := hwc
      obtain rfl : b = true := hb.mpr hpd
      exact ⟨rfl, hK nc (.val .unit) μ₁ (by simp [tmps_append, tmps, hlc]) hP (SVal.of_val rfl)⟩
  | .app f a, σ, n, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨gf, hgf, ga, hga, hg⟩ := hg
    have okf := gen_ok hgf hσ
    have oka := gen_ok hga (hσ.mono (Nat.le_add_right _ _))
    split at hg
    case h_1 i ts t hf ha =>
      -- the last argument: the precondition, then the result with the postcondition
      simp only [Option.some.injEq] at hg
      subst hg
      rw [hf] at okf
      rw [ha] at oka
      simp only [wrap_append] at hw
      simp only [wp]
      refine gen_sound hgf hfs hL hn hag hσ hw fun nf cf μ₁ hlf hwf hcf => ?_
      rw [hf] at hcf
      obtain ⟨g', hi, hfn, hleft, hargs⟩ := hcf
      have hl1 : (ρF.pushAll nf).tmps.length = n + tmps gf.steps := by
        rw [length_pushAll, hn, hlf]
      refine gen_sound hga hfs (hL.pushAll nf) hl1 (hag.pushAll (by rw [hn]; exact hσ) nf)
        (hσ.mono (Nat.le_add_right _ _)) hwf fun na ca μ₂ hla hwa hca => ?_
      rw [ha] at hca
      obtain ⟨_, rfl, rfl⟩ := hca
      have hl2 : ((ρF.pushAll nf).pushAll na).tmps.length =
          n + tmps gf.steps + tmps ga.steps := by
        rw [length_pushAll, hl1, hla]
      -- the arguments, as integers
      have hts := map_denote_pushAll na (ρ := ρF.pushAll nf) (by rw [hl1]; exact okf)
      have hvals : calleeArgs cf ++ [Value.int (t.denote ((ρF.pushAll nf).pushAll na))] =
          ((ts ++ [t]).map (·.denote ((ρF.pushAll nf).pushAll na))).map .int := by
        rw [hargs, List.map_append, hts]
        simp
      obtain ⟨hpre, hpost⟩ := hwa
      obtain ⟨lpre, lpost⟩ := hL i g' hi
      simp only [Callee.value]
      refine step_last hfn hleft (by rw [hvals]; exact lpre _ μ₂ hpre) fun v μ' hv => ?_
      rw [hvals] at hv
      obtain ⟨r, rfl, hr⟩ := lpost _ μ₂ v μ' hpre hv
      -- the result is the numbered integer `r`
      have htmp := tmp_push ((ρF.pushAll nf).pushAll na) r
      rw [hl2] at htmp
      have hts2 := map_denote_pushAll [.int r] (ρ := (ρF.pushAll nf).pushAll na)
        (ts := ts ++ [t]) (by
          rw [hl2]
          intro u hu
          simp only [List.mem_append, List.mem_singleton] at hu
          rcases hu with hu | rfl
          · exact (okf u hu).mono (by omega)
          · exact oka)
      have hP := hpost r (by
        show Formula.Env.preds _ _ (List.map _ _)
        rw [show ts ++ [t, .tmp (n + tmps gf.steps + tmps ga.steps)] =
          (ts ++ [t]) ++ [.tmp (n + tmps gf.steps + tmps ga.steps)] by simp, List.map_append]
        simp only [Formula.Env.push] at hts2 htmp
        simp only [Formula.Env.push, hts2, List.map_cons, List.map_nil, htmp]
        exact hr)
      simp only [wrap] at hP
      simp only [Formula.Env.push, pushAll_append] at hP htmp
      refine hK (nf ++ na ++ [.int r]) _ μ' (by simp [tmps_append, tmps, hlf, hla]) hP
        (SVal.of_val ?_)
      show _ = Value.int (Term.denote _ (.tmp _))
      rw [htmp]
    case h_2 i ts k t hf ha =>
      -- an argument before the last one: the function waits for the next one
      simp only [Option.some.injEq] at hg
      subst hg
      rw [hf] at okf
      simp only [wrap_append] at hw
      simp only [wp]
      refine gen_sound hgf hfs hL hn hag hσ hw fun nf cf μ₁ hlf hwf hcf => ?_
      rw [hf] at hcf
      obtain ⟨g', hi, hfn, hleft, hargs⟩ := hcf
      have hl1 : (ρF.pushAll nf).tmps.length = n + tmps gf.steps := by
        rw [length_pushAll, hn, hlf]
      refine gen_sound hga hfs (hL.pushAll nf) hl1 (hag.pushAll (by rw [hn]; exact hσ) nf)
        (hσ.mono (Nat.le_add_right _ _)) hwf fun na ca μ₂ hla hwa hca => ?_
      rw [ha] at hca
      obtain ⟨_, rfl, rfl⟩ := hca
      have hts := map_denote_pushAll na (ρ := ρF.pushAll nf) (by rw [hl1]; exact okf)
      simp only [Callee.value]
      refine step_next hfn hleft fun c' hfn' hleft' hargs' => ?_
      rw [pushAll_append] at hwa
      refine hK (nf ++ na) c' μ₂ (by simp [tmps_append, hlf, hla]) hwa
        ⟨g', hi, hfn', hleft', ?_⟩
      have hts' : ts.map (fun u => Value.int (u.denote ((ρF.pushAll nf).pushAll na))) =
          ts.map (fun u => Value.int (u.denote (ρF.pushAll nf))) :=
        List.map_congr_left fun u hu => by rw [Term.denote_pushAll _ na (by rw [hl1]; exact okf u hu)]
      rw [hargs', hargs, ← pushAll_append, List.map_append, hts']
      rfl
    case h_3 => cases hg
  | .lam .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _
  | .letrec .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _
  | .letand .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _
  | .nil, _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _
  | .cons .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _
  | .matchList .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _
  | .alloc .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _
  | .get .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _
  | .set .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _
  | .len .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _
  | .listLen .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _
  | .ref .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _
  | .deref .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _
  | .assign .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _
  | .ctor .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _
  | .raise .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _
  | .tryw .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _
  | .ctorCase .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _
  | .record .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _
  | .field .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _
  | .setField .., _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [gen] at hg

/-- `vc` is sound: its formula, in `ρF`, gives `wp` of `e` for `K`, if `Q` gives `K`. -/
theorem vc_sound {S : Contracts} {Γ : List RecFun} {fs : List (Var × Option Nat)}
    {σ : List (Var × SVal)} {n : Nat} {e : Expr} {Q : SVal → Formula} {ρF : Formula.Env}
    {ρ : Diva.Env} {μ : Store} {K : CPost}
    (h : (vc fs σ n e Q).denote ρF) (hfs : FunsOk ρ Γ fs) (hL : Links Γ ρF)
    (hn : ρF.tmps.length = n) (hσ : Agree σ ρ ρF) (hσb : SBelow n σ)
    (hQ : ∀ ns s c μ', (Q s).denote (ρF.pushAll ns) → s.Of Γ (ρF.pushAll ns) c → K c μ') :
    wp S Γ e K ρ μ := by
  unfold vc at h
  split at h
  case h_1 g hg =>
    exact gen_sound hg hfs hL hn hσ hσb h fun ns c μ' _ hq hc => hQ ns _ c μ' hq hc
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

/-- The contract of a function on integers. `pre` is on the arguments, `post` on the
    arguments then the result. -/
structure IntSpec where
  pre : List Int → Prop
  post : List Int → Prop

/-- `s` says what the contract `sp` says, on integers: `s.pre` implies the precondition,
    and the postcondition gives an integer result, where `s.post` holds. -/
def IntSpec.Link (s : IntSpec) (sp : FunSpec) : Prop :=
  (∀ ns μ, s.pre ns → sp.pre (ns.map .int) μ) ∧
  (∀ ns μ v μ', s.pre ns → sp.post (ns.map .int) μ v μ' → ∃ r, v = .int r ∧ s.post (ns ++ [r]))

/-- Each function of `Γ` with a contract `some s` in `specs` has a `Link` to `s`. -/
def SpecsOk : List RecFun → List (Option IntSpec) → Prop
  | g :: Γ, s :: ss => (match s with | some s => s.Link g.spec | none => True) ∧ SpecsOk Γ ss
  | _, _ => True

/-- The predicate `k + 1` of `bodyEnv`: the precondition of the function `k / 2` if `k`
    is even, its postcondition if `k` is odd. -/
def specPred (specs : List (Option IntSpec)) (k : Nat) (ns : List Int) : Prop :=
  match specs[k / 2]? with
  | some (some s) => if k % 2 = 0 then s.pre ns else s.post ns
  | _ => False

/-- The formula environment of a body that runs in `ρ`: the integers of `ρ`, the
    postcondition `post` as the predicate `0`, and the contracts `specs` of the functions
    of `Γ`. -/
def bodyEnv (ρ : Diva.Env) (post : Int → Prop) (specs : List (Option IntSpec)) :
    Formula.Env where
  ints := intOf ρ
  preds := fun k ns => match k, ns with
    | 0, [r] => post r
    | 0, _ => False
    | k + 1, ns => specPred specs k ns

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

theorem agree_params {ρ : Diva.Env} {post : Int → Prop} {specs : List (Option IntSpec)}
    {xs : List Var} (hx : xs.all (holdsInt ρ) = true) :
    Agree (params xs) ρ (bodyEnv ρ post specs) := by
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

/-- The contract in `specs` of the function `i` of `Γ`. -/
theorem SpecsOk.get : ∀ {Γ : List RecFun} {specs : List (Option IntSpec)} {i : Nat}
    {g : RecFun}, SpecsOk Γ specs → Γ[i]? = some g →
      ∀ s, specs[i]? = some (some s) → s.Link g.spec
  | [], _, _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, hs => by simp at hs
  | g :: Γ, s :: ss, 0, g', ⟨hl, _⟩, hg, s', hs => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hg hs
    subst hg hs
    exact hl
  | _ :: Γ, _ :: ss, i + 1, g', ⟨_, hok⟩, hg, s', hs => by
    simp only [List.getElem?_cons_succ] at hg hs
    exact hok.get hg s' hs

theorem links_bodyEnv {Γ : List RecFun} {ρ : Diva.Env} {post : Int → Prop}
    {specs : List (Option IntSpec)} (h : SpecsOk Γ specs) : Links Γ (bodyEnv ρ post specs) := by
  intro i g hg
  have hpre : ∀ ns, (bodyEnv ρ post specs).preds (2 * i + 1) ns ↔
      match specs[i]? with | some (some s) => s.pre ns | _ => False := by
    intro ns
    simp only [bodyEnv, specPred, show 2 * i / 2 = i by omega, show 2 * i % 2 = 0 by omega,
      ↓reduceIte]
  have hpost : ∀ ns, (bodyEnv ρ post specs).preds (2 * i + 2) ns ↔
      match specs[i]? with | some (some s) => s.post ns | _ => False := by
    intro ns
    simp only [bodyEnv, specPred, show (2 * i + 1) / 2 = i by omega,
      show (2 * i + 1) % 2 = 1 by omega]
    split <;> simp_all
  constructor
  · intro ns μ hp
    rw [hpre] at hp
    split at hp
    case h_1 s hs => exact (h.get hg s hs).1 ns μ hp
    case h_2 => exact hp.elim
  · intro ns μ v μ' hp hv
    rw [hpre] at hp
    split at hp
    case h_1 s hs =>
      obtain ⟨r, hr, hq⟩ := (h.get hg s hs).2 ns μ v μ' hp hv
      refine ⟨r, hr, ?_⟩
      rw [hpost, hs]
      exact hq
    case h_2 => exact hp.elim

/-- The body `e` of a function whose parameters `xs` hold integers in `ρ`: the formula
    of `e` for `post` on its result, simplified to `f`, gives `wp`, if `post` gives `K`.
    `fs` and `specs` give the functions of `Γ` that `e` calls, and their contracts.
    `diva prove` gives `f` written out, and `hf` lets the kernel compute it once. -/
theorem vc_body {S : Contracts} {Γ : List RecFun} {e : Expr} {K : CPost} {ρ : Diva.Env}
    {μ : Store} (xs : List Var) (post : Int → Prop) (fs : List (Var × Option Nat))
    (specs : List (Option IntSpec)) (f : Formula)
    (hf : simplify (vc fs (params xs) 0 e intPost) = f)
    (hx : xs.all (holdsInt ρ) = true) (hfs : FunsOk ρ Γ fs) (hs : SpecsOk Γ specs)
    (hK : ∀ r μ', post r → K (.val (.int r)) μ')
    (h : f.denote (bodyEnv ρ post specs)) : wp S Γ e K ρ μ := by
  subst hf
  apply vc_sound ((simplify_sound _ _).mp h) hfs (links_bodyEnv hs) rfl (agree_params hx)
    (sbelow_params xs)
  intro ns s c μ' hq hc
  cases s
  case int t =>
    obtain ⟨v, rfl, rfl⟩ := hc
    exact hK _ μ' hq
  case bool => exact hq.elim
  case unit => exact hq.elim
  case fn => exact hq.elim

end Diva.Vc
