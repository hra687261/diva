import Diva.Verify.Hoare
import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.Assert
import Lean.Elab.Tactic.ElabTerm

/-!
# Weakest preconditions (proved)

`wp S Γ e K` is a property of the environment and the store. If it holds before `e`,
every run of `e` gives a value, and `K` holds after it (`wp_sound`).
- `S`: the contracts of the functions defined by `let rec` inside `e`, by name.
- `Γ`: the functions with a contract that `e` can call.

`K` is about a `Callee`: the value of `e`, or a function of `Γ` after its first
arguments. So a curried call `f a₁ ... aₙ` is handled one argument at a time. The last
one asks for the precondition of `f` and assumes its postcondition. At
`let rec f x = body`, `wp` asks for a proof that `body` meets the contract of `f`,
assuming it at the recursive calls. This is sound because `wp_sound` is by induction on
the run, and a recursive call's run is part of the run of `body`.

To prove `HoareTriple P e Q`, prove that `P` implies `wp S [] e Q` (`hoareTriple_of_wp`). For
integer programs, `simp [wp]` then `omega` usually does it.

Supported: literals, names, binary operators, `if`, `let`, `assert`, lists, arrays, refs,
constructors, full calls of the functions of `Γ`, and `let rec` with a contract in `S`.
Anything else gives `False`. A contract reads the store before and after the call.
-/

namespace Diva

/-! The integer types: the contracts that `diva prove` writes say that a value of type
`int` of C is a signed integer of 32 bits, with `isSInt32`. `simp` unfolds these
predicates, so that `omega` sees the bounds. -/

/-- `x` is a signed integer of `bits` bits: from `-2^(bits-1)` to `2^(bits-1) - 1`. -/
@[simp] def isSInt (bits : Nat) (x : Int) : Prop := -2^(bits-1) ≤ x ∧ x ≤ 2^(bits-1) - 1

/-- `x` is an unsigned integer of `bits` bits: from `0` to `2^bits - 1`. -/
@[simp] def isUInt (bits : Nat) (x : Int) : Prop := 0 ≤ x ∧ x ≤ 2^bits - 1

@[simp] def isSInt8 (x : Int) : Prop := isSInt 8 x
@[simp] def isSInt16 (x : Int) : Prop := isSInt 16 x
/-- `x` is a signed integer of 32 bits, such as an `int` of C. -/
@[simp] def isSInt32 (x : Int) : Prop := isSInt 32 x
@[simp] def isSInt64 (x : Int) : Prop := isSInt 64 x
@[simp] def isUInt8 (x : Int) : Prop := isUInt 8 x
@[simp] def isUInt16 (x : Int) : Prop := isUInt 16 x
@[simp] def isUInt32 (x : Int) : Prop := isUInt 32 x
@[simp] def isUInt64 (x : Int) : Prop := isUInt 64 x

/-- The contract of a function: `pre` on the arguments and the store before the call.
    `post` on the arguments, the store before the call, the result, and the store after. -/
structure FunSpec where
  pre : List Value → Store → Prop
  post : List Value → Store → Value → Store → Prop

/-- The contracts of the functions defined by `let rec`, by function name. A contract
    may read the environment where its function is defined. A loop of C is a function
    defined by `let rec`: its invariant can name the locals around the loop. -/
abbrev Contracts := Var → Option (Env → FunSpec)

/-- No function has a contract. -/
def Contracts.none : Contracts := fun _ => Option.none
/-- A function named `name`, with the parameters `x` and `rest`, defined in the
    environment `ρ`, with its contract `spec`. `recursive` is `true` for
    `let rec name x ... = body`, and `false` for `let name x ... = body` (a function
    that can't call itself). `let f x y = body` is `let f x = fun y -> body`.
    `group`: the group of the closure (`let rec ... and ...`). -/
structure RecFun where
  name : Var
  recursive : Bool
  x : Var
  rest : List Var := []
  body : Expr
  ρ : Env
  spec : FunSpec
  group : Group := if recursive then [(name, x, lams rest body)] else []

/-- The value of the function `g`: its closure. -/
def RecFun.clos (g : RecFun) : Value := .clos g.group g.x (lams g.rest g.body) g.ρ

/-- The environment in which a call of `g` on its first argument `v` runs. -/
@[simp] def RecFun.env₁ (g : RecFun) (v : Value) : Env :=
  callEnv g.group g.x (lams g.rest g.body) g.ρ v

/-- What `wp` knows about a function value at a call. -/
inductive Callee where
  /-- The function `g` of `Γ`, before its first argument. -/
  | start : RecFun → Callee
  /-- The function `g` after the arguments `vs`. Its closure waits for the parameter
      `p`, in the environment `E`. `ps` are the parameters after `p`. -/
  | after : RecFun → List Value → Env → Var → List Var → Callee
  /-- Any value. -/
  | val : Value → Callee

/-- The value of `c`. -/
@[simp] def Callee.value : Callee → Value
  | .start g => g.clos
  | .after g _ E p ps => .clos [] p (lams ps g.body) E
  | .val v => v

/-- A postcondition on a `Callee`. -/
abbrev CPost := Callee → Store → Prop

/-- What a call needs so that `K` holds after it. The call gave `g` the arguments
    `vs`, and its environment is `E`. `ps` are the parameters of `g` that have no
    argument yet.
    - If `ps` is empty, the call runs the body of `g`. The arguments must satisfy the
      precondition, and the postcondition must give `K`.
    - Otherwise, the call gives the closure that waits for the next argument. -/
@[simp] def RecFun.stepResult (g : RecFun) (vs : List Value) (E : Env) (K : CPost)
    (μ : Store) : List Var → Prop
  | [] => g.spec.pre vs μ ∧ ∀ v μ', g.spec.post vs μ v μ' → K (.val v) μ'
  | p :: ps => K (.after g vs E p ps) μ

/-- What the call of `c` on the argument `va` needs, so that `K` holds after it.
    Only a function of `Γ` can be called. -/
@[simp] def Callee.step (va : Value) (K : CPost) (μ : Store) : Callee → Prop
  | .start g => g.stepResult [va] (g.env₁ va) K μ g.rest
  | .after g vs E p ps => g.stepResult (vs ++ [va]) ((p, va) :: E) K μ ps
  | .val _ => False

mutual

/-- The weakest precondition of `e` for the postcondition `K`, from `ρ` and `μ`. `Γ`
    lists the functions with a contract that `e` can call, innermost first. -/
def wp (S : Contracts) : List RecFun → Expr → CPost → Env → Store → Prop
  | _, .int n, K, _, μ => K (.val (.int n)) μ
  | _, .bool b, K, _, μ => K (.val (.bool b)) μ
  | _, .unit, K, _, μ => K (.val .unit) μ
  | _, .nil, K, _, μ => K (.val .nil) μ
  | Γ, .cons a b, K, ρ, μ =>
    wp S Γ a (fun ca μ₁ =>
      wp S Γ b (fun cb μ₂ => cb.value.isList = true ∧ K (.val (.cons ca.value cb.value)) μ₂)
        ρ μ₁) ρ μ
  -- the number of elements of a list
  | Γ, .listLen a, K, ρ, μ =>
    wp S Γ a (fun ca μ₁ => ca.value.isList = true ∧ K (.val (.int ca.value.lengthNat)) μ₁) ρ μ
  -- the branch for `[]`, and the branch for `h :: t`, with `x` and `xs` bound
  | Γ, .matchList s n x xs c, K, ρ, μ =>
    wp S Γ s (fun cs μ₁ => cs.value.isList = true ∧
      (cs.value = .nil → wp S Γ n K ρ μ₁) ∧
      (∀ vh vt, cs.value = .cons vh vt → wp S Γ c K ((xs, vt) :: (x, vh) :: ρ) μ₁)) ρ μ
  -- `C v`: the constructor `C` applied to the value of `e`
  | Γ, .ctor c e, K, ρ, μ =>
    wp S Γ e (fun ce μ₁ => K (.val (.ctor c ce.value)) μ₁) ρ μ
  -- `match s with C x -> hit | _ -> miss`: `s` gives a constructor applied to a value
  | Γ, .ctorCase s c x hit miss, K, ρ, μ =>
    wp S Γ s (fun cs μ₁ => cs.value.isCtor = true ∧
      (∀ v, cs.value = .ctor c v → wp S Γ hit K ((x, v) :: ρ) μ₁) ∧
      (∀ c' v, cs.value = .ctor c' v → c' ≠ c → wp S Γ miss K ρ μ₁)) ρ μ
  -- a function of `Γ`, found by its name, or any other value
  | Γ, .var x, K, ρ, μ =>
    match Γ.find? (·.name == x) with
    | some g => ρ.lookup x = some g.clos ∧ K (.start g) μ
    | none => ∃ v, ρ.lookup x = some v ∧ K (.val v) μ
  | Γ, .binop op a b, K, ρ, μ =>
    wp S Γ a (fun ca μ₁ =>
      wp S Γ b (fun cb μ₂ => ∃ v, op.denote ca.value cb.value = .ok v ∧ K (.val v) μ₂)
        ρ μ₁) ρ μ
  | Γ, .ite c t e, K, ρ, μ =>
    wp S Γ c (fun cc μ₁ => cc.value.isBool = true ∧
      (cc.value = .bool true → wp S Γ t K ρ μ₁) ∧
      (cc.value = .bool false → wp S Γ e K ρ μ₁)) ρ μ
  | Γ, .letin x a b, K, ρ, μ =>
    wp S Γ a (fun ca μ₁ => wp S Γ b K ((x, ca.value) :: ρ) μ₁) ρ μ
  -- `assert false` fails: `False`, without `K`, so that `simp` doesn't simplify `K` there
  | _, .assert (.bool false), _, _, _ => False
  | Γ, .assert c, K, ρ, μ =>
    wp S Γ c (fun cc μ₁ => cc.value = .bool true ∧ K (.val .unit) μ₁) ρ μ
  -- the store operations: each one must give a value, and `K` holds in the new store
  | Γ, .alloc _ n v, K, ρ, μ =>
    wp S Γ n (fun cn μ₁ => wp S Γ v (fun cv μ₂ =>
      ∃ w, (allocV μ₂ cn.value cv.value).1 = .ok w ∧
        K (.val w) (allocV μ₂ cn.value cv.value).2) ρ μ₁) ρ μ
  | Γ, .get a i, K, ρ, μ =>
    wp S Γ a (fun ca μ₁ => wp S Γ i (fun ci μ₂ =>
      ∃ w, getV μ₂ ca.value ci.value = .ok w ∧ K (.val w) μ₂) ρ μ₁) ρ μ
  | Γ, .set a i v, K, ρ, μ =>
    wp S Γ a (fun ca μ₁ => wp S Γ i (fun ci μ₂ => wp S Γ v (fun cv μ₃ =>
      ∃ w, (setV μ₃ ca.value ci.value cv.value).1 = .ok w ∧
        K (.val w) (setV μ₃ ca.value ci.value cv.value).2) ρ μ₂) ρ μ₁) ρ μ
  | Γ, .len a, K, ρ, μ =>
    wp S Γ a (fun ca μ₁ => ∃ w, lenV μ₁ ca.value = .ok w ∧ K (.val w) μ₁) ρ μ
  -- a record with one expression per field: the fields run as the list `Expr.ofList fs`
  | Γ, .record fs, K, ρ, μ =>
    wpList S Γ fs (fun cl μ₁ => K (.val (.record cl.value.elems)) μ₁) ρ μ
  | Γ, .field e i, K, ρ, μ =>
    wp S Γ e (fun ce μ₁ => ∃ w, fieldV ce.value i = .ok w ∧ K (.val w) μ₁) ρ μ
  | Γ, .setField e i v, K, ρ, μ =>
    wp S Γ e (fun ce μ₁ => wp S Γ v (fun cv μ₂ =>
      ∃ w, setFieldV ce.value i cv.value = .ok w ∧ K (.val w) μ₂) ρ μ₁) ρ μ
  | Γ, .ref _ e, K, ρ, μ =>
    wp S Γ e (fun ce μ₁ => K (.val (.ref μ₁.length)) (μ₁ ++ [[ce.value]])) ρ μ
  | Γ, .deref r, K, ρ, μ =>
    wp S Γ r (fun cr μ₁ => ∃ w, derefV μ₁ cr.value = .ok w ∧ K (.val w) μ₁) ρ μ
  | Γ, .assign r e, K, ρ, μ =>
    wp S Γ r (fun cr μ₁ => wp S Γ e (fun ce μ₂ =>
      ∃ w, (assignV μ₂ cr.value ce.value).1 = .ok w ∧
        K (.val w) (assignV μ₂ cr.value ce.value).2) ρ μ₁) ρ μ
  -- `f` has a contract `c ρ`, which may read the environment `ρ` where `f` is defined.
  -- For every first argument `va`, the body meets the contract (as in `wpBody`). It
  -- assumes the contract at recursive calls: `g`, which is `f`, is added to `Γ`. Then
  -- `e₂` runs with `f` defined. `let rec f x y = b` is `let rec f x = fun y -> b`.
  | Γ, .letrec f x body e₂, K, ρ, μ =>
    ∃ c, S f = some c ∧
      let g : RecFun := ⟨f, true, x, (splitLams body).1, (splitLams body).2, ρ, c ρ, [(f, x, body)]⟩
      (∀ va, if body.isLam then wpFun S (g :: Γ) (c ρ) [va] (callEnv [(f, x, body)] x body ρ va) body
        else ∀ μ₁, (c ρ).pre [va] μ₁ →
          wp S (g :: Γ) body (fun c' μ₂ => (c ρ).post [va] μ₁ c'.value μ₂)
            (callEnv [(f, x, body)] x body ρ va) μ₁) ∧
      wp S (g :: Γ) e₂ K ((f, .clos [(f, x, body)] x body ρ) :: ρ) μ
  -- the call of what `fn` gives, on what `a` gives (`Callee.step`)
  | Γ, .app fn a, K, ρ, μ =>
    wp S Γ fn (fun cf μ₁ => wp S Γ a (fun ca μ₂ => cf.step ca.value K μ₂) ρ μ₁) ρ μ
  -- `try e with x -> h`: `e` must not raise, so `h` never runs. `raise` is `False`: proved
  -- code never raises.
  | Γ, .tryw e _ _, K, ρ, μ => wp S Γ e K ρ μ
  | _, _, _, _, _ => False

/-- `wpBody` for a body `fun y -> b`: for every `y`, the proof obligation of `b`. The arguments
    `vs` come before `y`. Each call is on a part of the body, so the recursion is
    structural and `simp` can unfold it. -/
def wpFun (S : Contracts) (Γ : List RecFun) (sp : FunSpec) :
    List Value → Env → Expr → Prop
  | vs, E, .lam y b => ∀ v,
    if b.isLam then wpFun S Γ sp (vs ++ [v]) ((y, v) :: E) b
    else ∀ μ, sp.pre (vs ++ [v]) μ →
      wp S Γ b (fun c μ' => sp.post (vs ++ [v]) μ c.value μ') ((y, v) :: E) μ
  | _, _, _ => True

/-- `wp` of the list `Expr.ofList fs`, as `wp` of `cons` gives it (`wp_ofList`). -/
def wpList (S : Contracts) (Γ : List RecFun) : List Expr → CPost → Env → Store → Prop
  | [], K, _, μ => K (.val .nil) μ
  | f :: fs, K, ρ, μ =>
    wp S Γ f (fun cf μ₁ =>
      wpList S Γ fs (fun cl μ₂ => cl.value.isList = true ∧ K (.val (.cons cf.value cl.value)) μ₂)
        ρ μ₁) ρ μ

end

/-- `wpList` gives `wp` of the list `Expr.ofList fs`. -/
theorem wp_ofList {S : Contracts} {Γ : List RecFun} {ρ : Env} :
    ∀ {fs : List Expr} {K : CPost} {μ : Store},
      wp S Γ (Expr.ofList fs) K ρ μ = wpList S Γ fs K ρ μ
  | [], _, _ => by simp [wp, wpList]
  | f :: fs, K, μ => by
    simp only [Expr.ofList, wp, wpList, wp_ofList]

/-- The proof obligation of a function with the contract `sp` and the body `b`: what Lean
    must prove so that the function meets `sp`. If the arguments `vs` satisfy `sp.pre`, `b`
    meets `sp.post`. If `b` is a `fun`, see `wpFun`. -/
def wpBody (S : Contracts) (Γ : List RecFun) (sp : FunSpec) (vs : List Value) (E : Env)
    (b : Expr) : Prop :=
  if b.isLam then wpFun S Γ sp vs E b
  else ∀ μ, sp.pre vs μ → wp S Γ b (fun c μ' => sp.post vs μ c.value μ') E μ

/-- The proof obligation of `g`, after the arguments `vs`, in the environment `E`. `ps`
    are the parameters that have no argument yet. For all their arguments, if all the
    arguments satisfy the precondition of `g`, the body of `g` satisfies `wp` for the
    postcondition of `g`. Calls assume the contracts of `Γ`, which has `g`. -/
def RecFun.BodyFrom (g : RecFun) (S : Contracts) (Γ : List RecFun) :
    List Value → Env → List Var → Prop
  | vs, E, [] => ∀ μ, g.spec.pre vs μ →
    wp S Γ g.body (fun c μ' => g.spec.post vs μ c.value μ') E μ
  | vs, E, p :: ps => ∀ v, g.BodyFrom S Γ (vs ++ [v]) ((p, v) :: E) ps

/-- The proof obligation of `g`: `BodyFrom` for every first argument `v`. -/
def RecFun.BodyOk (g : RecFun) (S : Contracts) (Γ : List RecFun) : Prop :=
  ∀ v, g.BodyFrom S Γ [v] (g.env₁ v) g.rest

/-- `BodyFrom`, where the body must meet `post`. Calls still assume the contracts. -/
def RecFun.BodyFromPost (g : RecFun) (S : Contracts) (Γ : List RecFun)
    (post : List Value → Store → Value → Store → Prop) :
    List Value → Env → List Var → Prop
  | vs, E, [] => ∀ μ, g.spec.pre vs μ →
    wp S Γ g.body (fun c μ' => post vs μ c.value μ') E μ
  | vs, E, p :: ps => ∀ v, g.BodyFromPost S Γ post (vs ++ [v]) ((p, v) :: E) ps

/-- `BodyOk`, where the body must meet `post`. `diva prove` uses it to name the `ensures`
    that Lean can't prove. -/
def RecFun.BodyOkPost (g : RecFun) (S : Contracts) (Γ : List RecFun)
    (post : List Value → Store → Value → Store → Prop) : Prop :=
  ∀ v, g.BodyFromPost S Γ post [v] (g.env₁ v) g.rest

/-- `BodyOk S Γ` for each function of `gs`. -/
def AllBodyOk (S : Contracts) (Γ : List RecFun) : List RecFun → Prop
  | [] => True
  | g :: gs => g.BodyOk S Γ ∧ AllBodyOk S Γ gs

/-- `AllBodyOk` gives `BodyOk` for each function of `gs`. -/
theorem AllBodyOk.of_mem {S : Contracts} {Γ : List RecFun} {g : RecFun} :
    ∀ {gs : List RecFun}, AllBodyOk S Γ gs → g ∈ gs → g.BodyOk S Γ
  | [], _, hg => by cases hg
  | _ :: _, h, hg => by
    cases hg with
    | head => exact h.1
    | tail _ hg => exact AllBodyOk.of_mem h.2 hg

/-- Every function of `Γ` meets its contract. Each body is proved assuming the contracts of
    its group (`let rec ... and ...`) and of the functions before it. Partial correctness:
    calls that don't end prove nothing. -/
inductive Verified (S : Contracts) : List RecFun → Prop
  /-- No function. -/
  | nil : Verified S []
  /-- The group `gs`, defined after the functions `Γ`. -/
  | group (gs Γ : List RecFun) : Verified S Γ → AllBodyOk S (gs ++ Γ) gs →
      Verified S (gs ++ Γ)

/-- The function `g`, alone in its group, defined after the functions `Γ`. -/
theorem Verified.cons {S : Contracts} {g : RecFun} {Γ : List RecFun} (hv : Verified S Γ)
    (hg : g.BodyOk S (g :: Γ)) : Verified S (g :: Γ) :=
  Verified.group [g] Γ hv ⟨hg, trivial⟩

/-- A function of a verified `Γ` has its `BodyOk`, in some verified `Γ'`. -/
theorem Verified.of_mem {S : Contracts} {g : RecFun} {Γ : List RecFun} (hv : Verified S Γ)
    (hg : g ∈ Γ) : ∃ Γ', Verified S Γ' ∧ g.BodyOk S Γ' := by
  induction hv with
  | nil => cases hg
  | group gs Γ hΓ hgs ih =>
    rcases List.mem_append.mp hg with hin | hin
    case inl => exact ⟨gs ++ Γ, Verified.group gs Γ hΓ hgs, hgs.of_mem hin⟩
    case inr => exact ih hin

/-- The proof obligation `wpBody` of the body `b` gives `BodyFrom`, for a function `g` whose
    parameters after `vs` are those of `b`, and whose body is what comes after them. -/
theorem RecFun.bodyFrom_of_wpBody {S : Contracts} {g : RecFun} {Γ : List RecFun} :
    ∀ (b : Expr) {vs : List Value} {E : Env}, wpBody S Γ g.spec vs E b →
    (splitLams b).2 = g.body → g.BodyFrom S Γ vs E (splitLams b).1 := by
  intro b
  induction b with
  | lam y b ih =>
    intro vs E h hbody v
    -- `b` is the rest of the body, after `y`
    have hv : wpBody S Γ g.spec (vs ++ [v]) ((y, v) :: E) b := h v
    exact ih hv hbody
  | _ =>
    intro vs E h hbody
    simp only [wpBody, Expr.isLam] at h
    simp only [splitLams] at hbody ⊢
    intro μ hpre
    rw [← hbody]
    exact h μ hpre

/-- The proof obligation of `let rec f x = body` in `wp` gives `BodyOk` for `f`, as a `RecFun`. -/
theorem RecFun.bodyOk_of_wp {S : Contracts} {Γ : List RecFun} {f x : Var} {body : Expr}
    {ρ : Env} {sp : FunSpec}
    (h : ∀ va, wpBody S (⟨f, true, x, (splitLams body).1, (splitLams body).2, ρ, sp, [(f, x, body)]⟩ :: Γ) sp
      [va] (callEnv [(f, x, body)] x body ρ va) body) :
    RecFun.BodyOk ⟨f, true, x, (splitLams body).1, (splitLams body).2, ρ, sp, [(f, x, body)]⟩ S
      (⟨f, true, x, (splitLams body).1, (splitLams body).2, ρ, sp, [(f, x, body)]⟩ :: Γ) := by
  intro v
  simp only [RecFun.env₁, lams_splitLams]
  exact RecFun.bodyFrom_of_wpBody body (h v) rfl

/-- What `wp_sound` knows about a `Callee`: a function has its proof obligation (after its
    arguments so far), in some verified `Γ'`. -/
def Callee.Valid (S : Contracts) : Callee → Prop
  | .start g => ∃ Γ', Verified S Γ' ∧ g.BodyOk S Γ'
  | .after g vs E p ps => ∃ Γ', Verified S Γ' ∧ g.BodyFrom S Γ' vs E (p :: ps)
  | .val _ => True

/-- A call that gives `g` its arguments `vs`, in the environment `E`, with the
    parameters `ps` still without an argument, runs `b = lams ps g.body` in `E`. If
    `stepResult` holds, the run gives a `Callee` for which `K` holds.
    - If `ps` is empty, `b` is the body of `g`. `ihb` is `wp_sound` for its run.
    - Otherwise, `b` is a `fun`, and its run gives a closure. -/
theorem RecFun.stepResult_sound {S : Contracts} {g : RecFun} {Γ : List RecFun}
    {K : CPost} {vs : List Value} {E : Env} {μ μ' : Store} {b : Expr} {r : Outcome} :
    ∀ {ps : List Var}, b = lams ps g.body → Eval E μ b r μ' →
    (∀ Γ K, Verified S Γ → wp S Γ b K E μ →
      ∃ c : Callee, r = .ok c.value ∧ c.Valid S ∧ K c μ') →
    Verified S Γ → g.BodyFrom S Γ vs E ps → g.stepResult vs E K μ ps →
    ∃ c : Callee, r = .ok c.value ∧ c.Valid S ∧ K c μ'
  | [], hb, _, ihb, hv, hfrom, hstep => by
    obtain ⟨hpre, hpost⟩ := hstep
    subst hb
    obtain ⟨c, rc, _, hq⟩ := ihb Γ _ hv (hfrom μ hpre)
    exact ⟨.val c.value, rc, trivial, hpost _ μ' hq⟩
  | p :: ps, hb, he, _, hv, hfrom, hstep => by
    subst hb
    -- `b` is `fun p -> ...`: its run gives its closure, and doesn't change the store
    cases he
    exact ⟨.after g vs E p ps, rfl, ⟨Γ, hv, hfrom⟩, hstep⟩

/-- `Outcome.ok v = .ok c.value` gives `c.value = v`. -/
theorem Callee.value_of_ok {v : Value} {c : Callee} (h : Outcome.ok v = .ok c.value) :
    c.value = v := by
  injection h with h
  exact h.symm

/-- `wp` of `assert c`, as for any `c`: `c` gives `true`, then `K` holds. For
    `assert false`, `wp` is `False`, which gives it too. -/
theorem wp_assert {S : Contracts} {Γ : List RecFun} {c : Expr} {K : CPost} {ρ : Env}
    {μ : Store} (h : wp S Γ (.assert c) K ρ μ) :
    wp S Γ c (fun cc μ₁ => cc.value = .bool true ∧ K (.val .unit) μ₁) ρ μ := by
  by_cases hc : c = .bool false
  case pos =>
    subst hc
    simp [wp] at h
  case neg =>
    -- the general rule of `wp`, which needs `c` not to be `false`
    rw [wp] at h
    case x_5 => exact hc
    exact h

/-- **`wp` is sound**: if `wp S Γ e K ρ μ` holds and the functions of `Γ` meet their
    contracts, the run of `e` gives a value, and `K` holds for a `Callee` of that
    value. By induction on the run, so the run of a recursive call is covered by the
    induction hypothesis. -/
theorem wp_sound {S : Contracts} {ρ : Env} {μ : Store} {e : Expr} {r : Outcome}
    {μ' : Store} (h : Eval ρ μ e r μ') :
    ∀ Γ K, Verified S Γ → wp S Γ e K ρ μ →
      ∃ c : Callee, r = .ok c.value ∧ c.Valid S ∧ K c μ' := by
  induction h with
  | int | bool | unit | nil =>
    intro Γ K _ hw
    exact ⟨.val _, rfl, trivial, hw⟩
  | @var v _ _ x hl =>
    intro Γ K hv hw
    cases hfind : Γ.find? (·.name == x) with
    | none =>
      simp only [wp, hfind] at hw
      obtain ⟨v', hx, hk⟩ := hw
      rw [hl] at hx
      cases hx
      exact ⟨.val v, rfl, trivial, hk⟩
    | some g =>
      -- `x` is the name of the function `g` of `Γ`
      simp only [wp, hfind] at hw
      obtain ⟨hx, hk⟩ := hw
      rw [hl] at hx
      cases hx
      have hg : g ∈ Γ := List.mem_of_find?_eq_some hfind
      exact ⟨.start g, rfl, Verified.of_mem hv hg, hk⟩
  | @varErr _ _ x hl =>
    intro Γ K _ hw
    cases hfind : Γ.find? (·.name == x) with
    | none =>
      simp only [wp, hfind] at hw
      obtain ⟨v, hx, _⟩ := hw
      rw [hl] at hx
      cases hx
    | some g =>
      simp only [wp, hfind] at hw
      rw [hl] at hw
      cases hw.1
  | binop _ _ iha ihb =>
    intro Γ K hv hw
    obtain ⟨_, ra, _, hb⟩ := iha Γ _ hv hw
    cases ra
    obtain ⟨_, rb, _, v, hd, hq⟩ := ihb Γ _ hv hb
    cases rb
    exact ⟨.val v, hd, trivial, hq⟩
  | binopErrL _ iha =>
    intro Γ K hv hw
    obtain ⟨_, ra, _⟩ := iha Γ _ hv hw
    cases ra
  | binopErrR _ _ iha ihb =>
    intro Γ K hv hw
    obtain ⟨_, ra, _, hb⟩ := iha Γ _ hv hw
    cases ra
    obtain ⟨_, rb, _⟩ := ihb Γ _ hv hb
    cases rb
  | ifT _ _ ihc iht =>
    intro Γ K hv hw
    obtain ⟨cc, rc, _, _, hT, _⟩ := ihc Γ _ hv hw
    exact iht Γ K hv (hT (Callee.value_of_ok rc))
  | ifF _ _ ihc ihe =>
    intro Γ K hv hw
    obtain ⟨cc, rc, _, _, _, hF⟩ := ihc Γ _ hv hw
    exact ihe Γ K hv (hF (Callee.value_of_ok rc))
  | ifNotBool _ hnb ihc =>
    intro Γ K hv hw
    obtain ⟨cc, rc, _, hb, _⟩ := ihc Γ _ hv hw
    rw [Callee.value_of_ok rc] at hb
    rw [hb] at hnb
    cases hnb
  | ifErr _ ihc =>
    intro Γ K hv hw
    obtain ⟨_, rc, _⟩ := ihc Γ _ hv hw
    cases rc
  | letin _ _ iha ihb =>
    intro Γ K hv hw
    obtain ⟨_, ra, _, hb⟩ := iha Γ _ hv hw
    cases ra
    exact ihb Γ K hv hb
  | letinErr _ iha =>
    intro Γ K hv hw
    obtain ⟨_, ra, _⟩ := iha Γ _ hv hw
    cases ra
  | cons _ _ _ iha ihb =>
    intro Γ K hv hw
    obtain ⟨_, ra, _, hb⟩ := iha Γ _ hv hw
    cases ra
    obtain ⟨_, rb, _, _, hq⟩ := ihb Γ _ hv hb
    cases rb
    exact ⟨.val _, rfl, trivial, hq⟩
  | consNotList _ _ hnl iha ihb =>
    intro Γ K hv hw
    obtain ⟨_, ra, _, hb⟩ := iha Γ _ hv hw
    cases ra
    obtain ⟨_, rb, _, hl, _⟩ := ihb Γ _ hv hb
    cases rb
    -- `b` gave a list, by `wp`, and a value that isn't a list, by the run
    rw [hl] at hnl
    cases hnl
  | consErrL _ iha =>
    intro Γ K hv hw
    obtain ⟨_, ra, _⟩ := iha Γ _ hv hw
    cases ra
  | consErrR _ _ iha ihb =>
    intro Γ K hv hw
    obtain ⟨_, ra, _, hb⟩ := iha Γ _ hv hw
    cases ra
    obtain ⟨_, rb, _⟩ := ihb Γ _ hv hb
    cases rb
  | listLen _ _ iha =>
    intro Γ K hv hw
    obtain ⟨_, ra, _, _, hq⟩ := iha Γ _ hv hw
    cases ra
    exact ⟨.val _, rfl, trivial, hq⟩
  | listLenNotList _ hnl iha =>
    intro Γ K hv hw
    obtain ⟨_, ra, _, hl, _⟩ := iha Γ _ hv hw
    cases ra
    -- `a` gave a list, by `wp`, and a value that isn't a list, by the run
    rw [hl] at hnl
    cases hnl
  | listLenErr _ iha =>
    intro Γ K hv hw
    obtain ⟨_, ra, _⟩ := iha Γ _ hv hw
    cases ra
  | matchNil _ _ ihs ihn =>
    intro Γ K hv hw
    obtain ⟨_, rs, _, _, hn, _⟩ := ihs Γ _ hv hw
    exact ihn Γ K hv (hn (Callee.value_of_ok rs))
  | matchCons _ _ ihs ihc =>
    intro Γ K hv hw
    obtain ⟨_, rs, _, _, _, hc⟩ := ihs Γ _ hv hw
    exact ihc Γ K hv (hc _ _ (Callee.value_of_ok rs))
  | matchNotList _ hnl ihs =>
    intro Γ K hv hw
    obtain ⟨_, rs, _, hl, _⟩ := ihs Γ _ hv hw
    rw [Callee.value_of_ok rs] at hl
    rw [hl] at hnl
    cases hnl
  | matchErr _ ihs =>
    intro Γ K hv hw
    obtain ⟨_, rs, _⟩ := ihs Γ _ hv hw
    cases rs
  | assert _ ihc =>
    intro Γ K hv hw
    obtain ⟨_, _, _, _, hq⟩ := ihc Γ _ hv (wp_assert hw)
    exact ⟨.val .unit, rfl, trivial, hq⟩
  | assertF _ ihc =>
    intro Γ K hv hw
    obtain ⟨cc, rc, _, ht, _⟩ := ihc Γ _ hv (wp_assert hw)
    rw [Callee.value_of_ok rc] at ht
    cases ht
  | assertNotBool _ hnb ihc =>
    intro Γ K hv hw
    obtain ⟨cc, rc, _, ht, _⟩ := ihc Γ _ hv (wp_assert hw)
    rw [Callee.value_of_ok rc] at ht
    rw [ht] at hnb
    cases hnb
  | assertErr _ ihc =>
    intro Γ K hv hw
    obtain ⟨_, rc, _⟩ := ihc Γ _ hv (wp_assert hw)
    cases rc
  | @letrec f x body ρ _ _ _ _ _ ih =>
    intro Γ K hv hw
    obtain ⟨c, _, hbody, he⟩ := hw
    -- `f` meets its contract, so `Γ` with `f` is verified
    have hv' : Verified S
        (⟨f, true, x, (splitLams body).1, (splitLams body).2, ρ, c ρ, [(f, x, body)]⟩ :: Γ) :=
      Verified.cons hv (RecFun.bodyOk_of_wp hbody)
    exact ih _ K hv' he
  | app _ _ hb ihf iha ihb =>
    intro Γ K hv hw
    obtain ⟨cf, rf, hvalid, ha⟩ := ihf Γ _ hv hw
    obtain ⟨_, ra, _, hstep⟩ := iha Γ _ hv ha
    cases ra
    -- the called value is a function `g` of `Γ`, after some arguments (`Callee`)
    cases cf with
    | start g =>
      have hclos := Callee.value_of_ok rf
      simp only [Callee.value, RecFun.clos, Value.clos.injEq] at hclos
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hclos
      obtain ⟨Γ', hv', hok⟩ := hvalid
      exact RecFun.stepResult_sound rfl hb ihb hv' (hok _) hstep
    | after g vs E p ps =>
      have hclos := Callee.value_of_ok rf
      simp only [Callee.value, Value.clos.injEq] at hclos
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hclos
      obtain ⟨Γ', hv', hfrom⟩ := hvalid
      exact RecFun.stepResult_sound rfl hb ihb hv' (hfrom _) hstep
    | val v =>
      cases hstep
  | appNotFn _ hnf _ ihf iha =>
    intro Γ K hv hw
    obtain ⟨cf, rf, _, ha⟩ := ihf Γ _ hv hw
    obtain ⟨_, ra, _, hstep⟩ := iha Γ _ hv ha
    rw [← Callee.value_of_ok rf] at hnf
    -- the called value is a function of `Γ`, so it is a closure
    cases cf with
    | start g => cases hnf
    | after g vs E p ps => cases hnf
    | val v => cases hstep
  | appErrF _ ihf =>
    intro Γ K hv hw
    obtain ⟨_, rf, _⟩ := ihf Γ _ hv hw
    cases rf
  | appErrA _ _ ihf iha =>
    intro Γ K hv hw
    obtain ⟨_, rf, _, ha⟩ := ihf Γ _ hv hw
    obtain ⟨_, ra, _⟩ := iha Γ _ hv ha
    cases ra
  | alloc _ _ ihn ihv =>
    intro Γ K hv hw
    obtain ⟨_, rn, _, hn⟩ := ihn Γ _ hv hw
    cases rn
    obtain ⟨_, rv, _, w, hd, hq⟩ := ihv Γ _ hv hn
    cases rv
    exact ⟨.val w, hd, trivial, hq⟩
  | allocErrN _ ihn =>
    intro Γ K hv hw
    obtain ⟨_, rn, _⟩ := ihn Γ _ hv hw
    cases rn
  | allocErrV _ _ ihn ihv =>
    intro Γ K hv hw
    obtain ⟨_, rn, _, hn⟩ := ihn Γ _ hv hw
    cases rn
    obtain ⟨_, rv, _⟩ := ihv Γ _ hv hn
    cases rv
  | get _ _ iha ihi =>
    intro Γ K hv hw
    obtain ⟨_, ra, _, hi⟩ := iha Γ _ hv hw
    cases ra
    obtain ⟨_, ri, _, w, hd, hq⟩ := ihi Γ _ hv hi
    cases ri
    exact ⟨.val w, hd, trivial, hq⟩
  | getErrA _ iha =>
    intro Γ K hv hw
    obtain ⟨_, ra, _⟩ := iha Γ _ hv hw
    cases ra
  | getErrI _ _ iha ihi =>
    intro Γ K hv hw
    obtain ⟨_, ra, _, hi⟩ := iha Γ _ hv hw
    cases ra
    obtain ⟨_, ri, _⟩ := ihi Γ _ hv hi
    cases ri
  | set _ _ _ iha ihi ihv =>
    intro Γ K hv hw
    obtain ⟨_, ra, _, hi⟩ := iha Γ _ hv hw
    cases ra
    obtain ⟨_, ri, _, hvv⟩ := ihi Γ _ hv hi
    cases ri
    obtain ⟨_, rv, _, w, hd, hq⟩ := ihv Γ _ hv hvv
    cases rv
    exact ⟨.val w, hd, trivial, hq⟩
  | setErrA _ iha =>
    intro Γ K hv hw
    obtain ⟨_, ra, _⟩ := iha Γ _ hv hw
    cases ra
  | setErrI _ _ iha ihi =>
    intro Γ K hv hw
    obtain ⟨_, ra, _, hi⟩ := iha Γ _ hv hw
    cases ra
    obtain ⟨_, ri, _⟩ := ihi Γ _ hv hi
    cases ri
  | setErrV _ _ _ iha ihi ihv =>
    intro Γ K hv hw
    obtain ⟨_, ra, _, hi⟩ := iha Γ _ hv hw
    cases ra
    obtain ⟨_, ri, _, hvv⟩ := ihi Γ _ hv hi
    cases ri
    obtain ⟨_, rv, _⟩ := ihv Γ _ hv hvv
    cases rv
  | len _ iha =>
    intro Γ K hv hw
    obtain ⟨_, ra, _, w, hd, hq⟩ := iha Γ _ hv hw
    cases ra
    exact ⟨.val w, hd, trivial, hq⟩
  | lenErr _ iha =>
    intro Γ K hv hw
    obtain ⟨_, ra, _⟩ := iha Γ _ hv hw
    cases ra
  | ref _ ihe =>
    intro Γ K hv hw
    obtain ⟨_, re, _, hq⟩ := ihe Γ _ hv hw
    cases re
    exact ⟨.val _, rfl, trivial, hq⟩
  | refErr _ ihe =>
    intro Γ K hv hw
    obtain ⟨_, re, _⟩ := ihe Γ _ hv hw
    cases re
  | deref _ ihr =>
    intro Γ K hv hw
    obtain ⟨_, rr, _, w, hd, hq⟩ := ihr Γ _ hv hw
    cases rr
    exact ⟨.val w, hd, trivial, hq⟩
  | derefErr _ ihr =>
    intro Γ K hv hw
    obtain ⟨_, rr, _⟩ := ihr Γ _ hv hw
    cases rr
  | assign _ _ ihr ihe =>
    intro Γ K hv hw
    obtain ⟨_, rr, _, he⟩ := ihr Γ _ hv hw
    cases rr
    obtain ⟨_, re, _, w, hd, hq⟩ := ihe Γ _ hv he
    cases re
    exact ⟨.val w, hd, trivial, hq⟩
  | assignErrR _ ihr =>
    intro Γ K hv hw
    obtain ⟨_, rr, _⟩ := ihr Γ _ hv hw
    cases rr
  | assignErrV _ _ ihr ihe =>
    intro Γ K hv hw
    obtain ⟨_, rr, _, he⟩ := ihr Γ _ hv hw
    cases rr
    obtain ⟨_, re, _⟩ := ihe Γ _ hv he
    cases re
  | ctor _ ihe =>
    intro Γ K hv hw
    obtain ⟨_, re, _, hq⟩ := ihe Γ _ hv hw
    cases re
    exact ⟨.val _, rfl, trivial, hq⟩
  | ctorErr _ ihe =>
    intro Γ K hv hw
    obtain ⟨_, re, _⟩ := ihe Γ _ hv hw
    cases re
  | ctorHit _ _ ihs ihh =>
    intro Γ K hv hw
    obtain ⟨_, rs, _, _, hh, _⟩ := ihs Γ _ hv hw
    exact ihh Γ K hv (hh _ (Callee.value_of_ok rs))
  | ctorMiss _ hne _ ihs ihm =>
    intro Γ K hv hw
    obtain ⟨_, rs, _, _, _, hm⟩ := ihs Γ _ hv hw
    exact ihm Γ K hv (hm _ _ (Callee.value_of_ok rs) hne)
  | ctorCaseNotCtor _ hnc ihs =>
    intro Γ K hv hw
    obtain ⟨_, rs, _, hc, _⟩ := ihs Γ _ hv hw
    -- `s` gave a constructor, by `wp`, and a value that isn't one, by the run
    rw [Callee.value_of_ok rs] at hc
    rw [hc] at hnc
    cases hnc
  | ctorCaseErr _ ihs =>
    intro Γ K hv hw
    obtain ⟨_, rs, _⟩ := ihs Γ _ hv hw
    cases rs
  | field _ ihe =>
    intro Γ K hv hw
    obtain ⟨_, re, _, w, hd, hq⟩ := ihe Γ _ hv hw
    cases re
    exact ⟨.val w, hd, trivial, hq⟩
  | record _ ihe =>
    intro Γ K hv hw
    rw [wp, ← wp_ofList] at hw
    obtain ⟨_, re, _, hq⟩ := ihe Γ _ hv hw
    cases re
    exact ⟨.val _, rfl, trivial, hq⟩
  | recordErr _ ihe =>
    intro Γ K hv hw
    rw [wp, ← wp_ofList] at hw
    obtain ⟨_, re, _⟩ := ihe Γ _ hv hw
    cases re
  | fieldErr _ ihe =>
    intro Γ K hv hw
    obtain ⟨_, re, _⟩ := ihe Γ _ hv hw
    cases re
  | setField _ _ ihe ihv =>
    intro Γ K hv hw
    obtain ⟨_, re, _, hvv⟩ := ihe Γ _ hv hw
    cases re
    obtain ⟨_, rv, _, w, hd, hq⟩ := ihv Γ _ hv hvv
    cases rv
    exact ⟨.val w, hd, trivial, hq⟩
  | setFieldErrR _ ihe =>
    intro Γ K hv hw
    obtain ⟨_, re, _⟩ := ihe Γ _ hv hw
    cases re
  | setFieldErrV _ _ ihe ihv =>
    intro Γ K hv hw
    obtain ⟨_, re, _, hvv⟩ := ihe Γ _ hv hw
    cases re
    obtain ⟨_, rv, _⟩ := ihv Γ _ hv hvv
    cases rv
  | tryOk _ ihe =>
    intro Γ K hv hw
    exact ihe Γ K hv hw
  | tryCatch _ _ ihe _ =>
    intro Γ K hv hw
    obtain ⟨_, re, _⟩ := ihe Γ K hv hw
    cases re
  | tryErr _ _ ihe =>
    intro Γ K hv hw
    obtain ⟨_, re, _⟩ := ihe Γ K hv hw
    cases re
  | _ =>
    intro Γ K _ hw
    simp [wp] at hw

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

/-- Prove a goal of integer arithmetic made of `∧`, `→` and `∀`, such as what `simp [wp]`
    leaves: introduce, split each `∧` (in every goal: `repeat'`), use the guards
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

/-- As `split_omega`, but an equation `x = t` that `intro` gives is substituted, and the
    goal is simplified again. The contract of a loop gives such equations: `wp` names the
    arguments of the loop, such as `va`, before its `pre` gives `va = .int i`. -/
macro "split_subst_omega" : tactic =>
  `(tactic| (repeat' (first | (intro h; subst h; try simp) | intro_store | (intro) |
    (apply And.intro))) <;>
    omega_store)

/-- Prove a goal about lists and integers, such as what `simp [wp]` leaves for a function
    on lists. As `split_omega`, and also: substitute an equation `t = h :: r`, split a
    `match` into its cases, and prove the parts that aren't arithmetic by `simp_all`,
    which knows the lengths of lists (`Value.lengthNat`). -/
macro "split_lists" : tactic =>
  `(tactic| (repeat' (first
      | (intro h; subst h; try simp_all [Value.lengthNat, Value.isList, Value.isProperList])
      | (intro)
      | (apply And.intro)
      | (split <;> simp_all [Value.lengthNat, Value.isList, Value.isProperList]))) <;>
    first | omega | simp_all)

open Lean Meta Elab Tactic in
/-- `kernel_show P`: the goal becomes `P`, as with `show`, but only the kernel checks that `P`
    is the goal, when it checks the theorem. The kernel shares its work on the terms. `show`
    doesn't, and takes a time exponential in the number of `forallInt`s of a `Formula`. -/
elab "kernel_show " t:term : tactic => withMainContext do
  let g ← getMainGoal
  let p ← instantiateMVars (← elabTerm t (mkSort .zero))
  let g' ← mkFreshExprSyntheticOpaqueMVar p (← g.getTag)
  g.assign g'
  replaceMainGoal [g'.mvarId!]

/-- A contract holds if its precondition implies the weakest precondition, with the
    contracts `S` of the functions defined by `let rec`. -/
theorem hoareTriple_of_wp (S : Contracts) {P : Pre} {e : Expr} {Q : Post}
    (h : ∀ ρ μ, P ρ μ → wp S [] e (fun c μ => Q c.value μ) ρ μ) : HoareTriple P e Q := by
  intro ρ μ hp r μ' he
  obtain ⟨c, rc, _, hq⟩ := wp_sound he [] _ .nil (h ρ μ hp)
  exact ⟨c.value, rc, hq⟩

/-- If the functions `Γ` meet their contracts and `wp` holds for `e` from `ρ` and `μ`,
    every run of `e` gives a value that satisfies `Q`. In particular, `e` doesn't
    fail. To prove `wp` for `e`, each call in `e` must get arguments that satisfy the
    precondition of the function that it calls. -/
theorem Holds.of_wp {S : Contracts} {Γ : List RecFun} {e : Expr} {Q : Post} {ρ : Env}
    {μ : Store} (hv : Verified S Γ) (h : wp S Γ e (fun c μ => Q c.value μ) ρ μ) :
    Holds e Q ρ μ := by
  intro r μ' he
  obtain ⟨c, rc, _, hq⟩ := wp_sound he Γ _ hv h
  exact ⟨c.value, rc, hq⟩

/-- `g` meets its contract, after the arguments `vs`, in the environment `E`. `ps` are
    the parameters that have no argument yet. For all their arguments, if all the
    arguments satisfy the precondition of `g`, the run of the body of `g` gives a value
    that satisfies the postcondition of `g`. -/
def RecFun.MeetsFrom (g : RecFun) : List Value → Env → List Var → Prop
  | vs, E, [] => ∀ μ, g.spec.pre vs μ → Holds g.body (fun v μ' => g.spec.post vs μ v μ') E μ
  | vs, E, p :: ps => ∀ v, g.MeetsFrom (vs ++ [v]) ((p, v) :: E) ps

/-- The function `g` meets its contract: a call of `g` on arguments that satisfy its
    precondition gives a value that satisfies its postcondition. A call of `g` on its
    first argument `v` runs in `g.env₁ v` (`Eval.app`). Each next argument is added
    to that environment. -/
def RecFun.Meets (g : RecFun) : Prop :=
  ∀ v, g.MeetsFrom [v] (g.env₁ v) g.rest

/-- The proof obligation of `g` after the arguments `vs` (`BodyFrom`) gives `MeetsFrom`. -/
theorem RecFun.meetsFrom_of_bodyFrom {S : Contracts} {g : RecFun} {Γ : List RecFun}
    (h : Verified S Γ) :
    ∀ {ps : List Var} {vs : List Value} {E : Env},
    g.BodyFrom S Γ vs E ps → g.MeetsFrom vs E ps
  | [], _, _, hfrom => by
    intro μ hpre r μ' he
    obtain ⟨c, rc, _, hq⟩ := wp_sound he Γ _ h (hfrom μ hpre)
    exact ⟨c.value, rc, hq⟩
  | p :: ps, vs, E, hfrom => by
    intro v
    exact meetsFrom_of_bodyFrom h (hfrom v)

/-- If the proof obligations of the functions `Γ` hold, then each function `g` of `Γ`
    meets its contract. -/
theorem RecFun.meets_of_verified {S : Contracts} {g : RecFun} {Γ : List RecFun}
    (h : Verified S Γ) (hg : g ∈ Γ) : g.Meets := by
  obtain ⟨Γ', hv, hok⟩ := Verified.of_mem h hg
  intro v
  exact meetsFrom_of_bodyFrom hv (hok v)

end Diva
