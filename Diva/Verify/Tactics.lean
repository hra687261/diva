import Diva.Verify.Hoare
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
/-- Each application of `op` to `n` arguments in `e` that has no bound variable. -/
partial def opApps (op : Name) (n : Nat) (e : Lean.Expr) : List Lean.Expr :=
  let here := if e.isAppOfArity op n && !e.hasLooseBVars then [e] else []
  here ++ match e with
    | .app f a => opApps op n f ++ opApps op n a
    | .lam _ t b _ | .forallE _ t b _ => opApps op n t ++ opApps op n b
    | .letE _ t v b _ => opApps op n t ++ opApps op n v ++ opApps op n b
    | .mdata _ b => opApps op n b
    | _ => []

/-! Reads of an array parameter, whose elements a contract describes (`Store.elemsIn`). -/

/-- A read of an array doesn't fail exactly when the index is in bounds. -/
theorem getV_isOk (μ : Store) (a : Value) (i : Int) :
    (getV μ a (.int i)).isOk = true ↔ 0 ≤ i ∧ i < μ.alen a := by
  cases a
  case arr l =>
    simp only [getV, Store.alen, Store.cells]
    cases h : μ[l]?
    case none => simp [Outcome.isOk]
    case some arr =>
      by_cases hi : 0 ≤ i ∧ i < arr.length
      case pos => simp [hi, Outcome.isOk]
      case neg => simp [hi, Outcome.isOk]
  all_goals simp [getV, Store.alen, Store.cells, Outcome.isOk]

/-- A write to an array doesn't fail exactly when the index is in bounds. -/
theorem setV_isOk (μ : Store) (a : Value) (i : Int) (v : Value) :
    (setV μ a (.int i) v).1.isOk = true ↔ 0 ≤ i ∧ i < μ.alen a := by
  cases a
  case arr l =>
    simp only [setV, Store.alen, Store.cells]
    cases h : μ[l]?
    case none => simp [Outcome.isOk]
    case some arr =>
      by_cases hi : 0 ≤ i ∧ i < arr.length
      case pos => simp [hi, Outcome.isOk]
      case neg => simp [hi, Outcome.isOk]
  all_goals simp [setV, Outcome.isOk, Store.alen, Store.cells]

/-- A read of an array gives the integer `Store.elem`, of the type of its elements. -/
theorem getV_ok_elem {μ : Store} {a v : Value} {i : Int} {p : Int → Prop}
    (hp : μ.elemsIn a p) (h : getV μ a (.int i) = .ok v) :
    v = .int (μ.elem a i) ∧ p (μ.elem a i) := by
  unfold Store.elemsIn at hp
  obtain ⟨l, c, rfl, hl, hc⟩ := hp
  simp only [getV, hl] at h
  by_cases hi : 0 ≤ i ∧ i < c.length
  case neg => simp [hi] at h
  case pos =>
    simp only [hi, and_self, ite_true, Outcome.ok.injEq] at h
    obtain ⟨n, hn, hpn⟩ := hc _ (List.getElem_mem (by omega : i.toNat < c.length))
    have hv : v = .int n := by
      rw [← h, getElem!_pos c i.toNat (by omega), hn]
    have he : μ.elem (.arr l) i = n := by
      simp [Store.elem, Store.cells, hl, List.getElem?_eq_getElem (by omega : i.toNat < c.length), hn]
    rw [he]
    exact ⟨hv, hpn⟩

/-- The arrays of `μ` keep their elements in `μ ++ r`. -/
theorem cells_append {μ : Store} {a : Value} {p : Int → Prop} (he : μ.elemsIn a p) (r : Store) :
    (μ ++ r).cells a = μ.cells a := by
  unfold Store.elemsIn at he
  obtain ⟨l, c, rfl, hl, _⟩ := he
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hl
  simp [Store.cells, List.getElem?_append_left hlt]

/-- `Store.elemsIn` holds in `μ ++ r` if it holds in `μ`. -/
theorem elemsIn_append {μ : Store} {a : Value} {p : Int → Prop} (he : μ.elemsIn a p) (r : Store) :
    (μ ++ r).elemsIn a p := by
  unfold Store.elemsIn at he ⊢
  obtain ⟨l, c, rfl, hl, hc⟩ := he
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hl
  exact ⟨l, c, rfl, by rw [List.getElem?_append_left hlt, hl], hc⟩

/-- `Store.elem` is the same in `μ ++ r` as in `μ`, on an array of `μ`. -/
theorem elem_append {μ : Store} {a : Value} {p : Int → Prop} (he : μ.elemsIn a p) (r : Store) :
    (μ ++ r).elem a = μ.elem a := by
  funext i
  simp only [Store.elem, cells_append he r]

/-- `Store.alen` is the same in `μ ++ r` as in `μ`, on an array of `μ`. -/
theorem alen_append {μ : Store} {a : Value} {p : Int → Prop} (he : μ.elemsIn a p) (r : Store) :
    (μ ++ r).alen a = μ.alen a := by
  simp only [Store.alen, cells_append he r]

/-- `Array.make` keeps the store before as a prefix. -/
theorem prefix_allocV {μ₀ μ : Store} (h : μ₀ <+: μ) (n v : Value) : μ₀ <+: (allocV μ n v).2 := by
  cases n
  case int n =>
    by_cases hn : n < 0
    case pos => simpa [allocV, hn] using h
    case neg => simpa [allocV, hn] using h.trans (List.prefix_append _ _)
  all_goals simpa [allocV] using h

/-- `ref v` keeps the store before as a prefix. -/
theorem prefix_refV {μ₀ μ : Store} (h : μ₀ <+: μ) (v : Value) : μ₀ <+: (refV μ v).2 :=
  h.trans (List.prefix_append _ _)

/-- `μ.set l x` keeps the prefix `μ₀` of `μ` if `l` is after it. -/
theorem prefix_set {μ₀ μ : Store} (h : μ₀ <+: μ) {l : Nat} (hl : μ₀.length ≤ l) (x : List Value) :
    μ₀ <+: μ.set l x := by
  obtain ⟨t, rfl⟩ := h
  rw [List.set_append_right _ _ hl]
  exact List.prefix_append _ _

/-- A write to an array after the prefix `μ₀` keeps it. -/
theorem prefix_setV {μ₀ μ : Store} (h : μ₀ <+: μ) {a : Value} (ha : ∀ l, a = .arr l → μ₀.length ≤ l)
    (i v : Value) : μ₀ <+: (setV μ a i v).2 := by
  cases a with
  | arr l =>
    cases i with
    | int i =>
      simp only [setV]
      cases hμ : μ[l]? with
      | none => exact h
      | some c =>
        by_cases hi : 0 ≤ i ∧ i < c.length
        · simp only [hi, and_self, ite_true]
          exact prefix_set h (ha l rfl) _
        · simp only [hi, ite_false]
          exact h
    | _ => exact h
  | _ => exact h

/-- A write to a ref after the prefix `μ₀` keeps it. -/
theorem prefix_assignV {μ₀ μ : Store} (h : μ₀ <+: μ) {r : Value} (hr : ∀ l, r = .ref l → μ₀.length ≤ l)
    (v : Value) : μ₀ <+: (assignV μ r v).2 := by
  cases r with
  | ref l =>
    simp only [assignV]
    cases hμ : μ[l]? with
    | none => exact h
    | some _ => exact prefix_set h (hr l rfl) _
  | _ => exact h


/-- `Array.make` with a length that isn't negative. -/
theorem allocV_int (μ : Store) (n : Int) (v : Value) (h : 0 ≤ n) :
    allocV μ (.int n) v = (.ok (.arr μ.length), μ ++ [List.replicate n.toNat v]) := by
  simp [allocV, Int.not_lt.mpr h]

/-- A write to an array after the prefix `μ` leaves `μ` as it is. -/
theorem setV_append_right (μ r : Store) (l : Nat) (h : μ.length ≤ l) (i v : Value) :
    setV (μ ++ r) (.arr l) i v =
      ((setV r (.arr (l - μ.length)) i v).1, μ ++ (setV r (.arr (l - μ.length)) i v).2) := by
  cases i <;> simp only [setV, List.getElem?_append_right h]
  cases hr : r[l - μ.length]? <;> simp only
  split <;> simp [List.set_append_right _ _ h]

/-- A write to the first array of a store. -/
theorem setV_cons_zero (c : List Value) (r : Store) (i : Int) (v : Value) :
    setV (c :: r) (.arr 0) (.int i) v =
      if 0 ≤ i ∧ i < c.length then (.ok .unit, c.set i.toNat v :: r)
      else (.err .outOfBounds, c :: r) := by
  simp [setV]

/-- A write to an array after the first one. -/
theorem setV_cons_succ (c : List Value) (r : Store) (k : Nat) (i v : Value) :
    setV (c :: r) (.arr (k + 1)) i v = ((setV r (.arr k) i v).1, c :: (setV r (.arr k) i v).2) := by
  cases i <;> simp only [setV, List.getElem?_cons_succ]
  cases hr : r[k]? <;> simp only
  split <;> simp

/-- A read of an array after the prefix `μ`. -/
theorem getV_append_right (μ r : Store) (l : Nat) (h : μ.length ≤ l) (i : Value) :
    getV (μ ++ r) (.arr l) i = getV r (.arr (l - μ.length)) i := by
  cases i <;> simp [getV, List.getElem?_append_right h]

/-- The cells of an array after the prefix `μ`. -/
theorem cells_append_right (μ r : Store) (l : Nat) (h : μ.length ≤ l) :
    (μ ++ r).cells (.arr l) = r.cells (.arr (l - μ.length)) := by
  simp [Store.cells, List.getElem?_append_right h]

/-- `Store.elem` of an array after the prefix `μ`. -/
theorem elem_append_right (μ r : Store) (l : Nat) (h : μ.length ≤ l) :
    (μ ++ r).elem (.arr l) = r.elem (.arr (l - μ.length)) := by
  funext i
  simp only [Store.elem, cells_append_right μ r l h]

/-- `Store.alen` of an array after the prefix `μ`. -/
theorem alen_append_right (μ r : Store) (l : Nat) (h : μ.length ≤ l) :
    (μ ++ r).alen (.arr l) = r.alen (.arr (l - μ.length)) := by
  simp only [Store.alen, cells_append_right μ r l h]

/-- `Store.elemsIn` of an array after the prefix `μ`. -/
theorem elemsIn_append_right (μ r : Store) (l : Nat) (h : μ.length ≤ l) (p : Int → Prop) :
    (μ ++ r).elemsIn (.arr l) p = r.elemsIn (.arr (l - μ.length)) p := by
  unfold Store.elemsIn
  simp [List.getElem?_append_right h]

/-- The cells of the first array of a store. -/
theorem cells_cons_zero (c : List Value) (r : Store) : Store.cells (c :: r) (.arr 0) = c := by
  simp [Store.cells]

/-- The cells of an array after the first one. -/
theorem cells_cons_succ (c : List Value) (r : Store) (k : Nat) :
    Store.cells (c :: r) (.arr (k + 1)) = r.cells (.arr k) := by
  simp [Store.cells]

/-- `Store.elem` in a store whose first array is known, from its cells. -/
theorem elem_cons (c : List Value) (r : Store) (a : Value) (i : Int) :
    Store.elem (c :: r) a i =
      match (Store.cells (c :: r) a)[i.toNat]? with
      | some (.int n) => n
      | _ => 0 := rfl

/-- `Store.alen` in a store whose first array is known, from its cells. -/
theorem alen_cons (c : List Value) (r : Store) (a : Value) :
    Store.alen (c :: r) a = (Store.cells (c :: r) a).length := rfl

/-- `Store.elemsIn` of the first array of a store. -/
theorem elemsIn_cons_zero (c : List Value) (r : Store) (p : Int → Prop) :
    Store.elemsIn (c :: r) (.arr 0) p = ∀ v ∈ c, ∃ n, v = .int n ∧ p n := by
  unfold Store.elemsIn
  simp

/-- `Store.elemsIn` of an array after the first one. -/
theorem elemsIn_cons_succ (c : List Value) (r : Store) (k : Nat) (p : Int → Prop) :
    Store.elemsIn (c :: r) (.arr (k + 1)) p = r.elemsIn (.arr k) p := by
  unfold Store.elemsIn
  simp

/-- Two reads of the same array at the same index give the same element, as a fact that
    `omega` can use: it treats each `Store.elem μ a i` as an unknown. -/
theorem elem_congr (μ : Store) (a : Value) (i j : Int) : i ≠ j ∨ μ.elem a i = μ.elem a j := by
  by_cases h : i = j
  case pos => exact .inr (h ▸ rfl)
  case neg => exact .inl h

/-- A write keeps the length of every array. -/
theorem alen_setV (μ : Store) (a i v b : Value) : (setV μ a i v).2.alen b = μ.alen b := by
  cases a <;> cases i <;> simp only [setV]
  rename_i l i
  cases h : μ[l]? <;> simp only
  rename_i c
  split
  · cases b <;> simp only [Store.alen, Store.cells]
    rename_i m
    by_cases hm : l = m
    · subst hm; simp [h]
    · simp [hm]
  · rfl

/-- An allocation doesn't shorten an array. -/
theorem alen_allocV_le (μ : Store) (n v b : Value) : μ.alen b ≤ (allocV μ n v).2.alen b := by
  cases n <;> simp only [allocV] <;> try exact Int.le_refl _
  rename_i n
  split
  · exact Int.le_refl _
  · cases b <;> simp only [Store.alen, Store.cells, Int.le_refl]
    rename_i m
    by_cases hm : m < μ.length
    · simp [List.getElem?_append_left hm]
    · simp [List.getElem?_eq_none (Nat.le_of_not_lt hm)]

/-- An array of a fact `Store.elemsIn` is an address. -/
theorem elemsIn_arr {μ : Store} {a : Value} {p : Int → Prop} (he : μ.elemsIn a p) : ∃ l, a = .arr l := by
  unfold Store.elemsIn at he
  obtain ⟨l, _, rfl, _⟩ := he
  exact ⟨l, rfl⟩

/-- A write of an integer `x` that satisfies `p` keeps `Store.elemsIn`. -/
theorem elemsIn_setV {μ : Store} {b : Value} {p : Int → Prop} (he : μ.elemsIn b p) (a i : Value)
    {x : Int} (hx : p x) : (setV μ a i (.int x)).2.elemsIn b p := by
  unfold Store.elemsIn at he ⊢
  obtain ⟨m, c, rfl, hm, hc⟩ := he
  cases a <;> cases i <;> simp only [setV] <;> try exact ⟨m, c, rfl, hm, hc⟩
  rename_i l i
  cases h : μ[l]? <;> simp only <;> try exact ⟨m, c, rfl, hm, hc⟩
  rename_i d
  split
  · by_cases hlm : l = m
    · subst hlm
      rw [hm] at h; cases h
      refine ⟨l, c.set i.toNat (.int x), rfl, by simp [List.getElem?_set, hm], ?_⟩
      intro v hv
      rcases List.mem_or_eq_of_mem_set hv with hv | rfl
      · exact hc v hv
      · exact ⟨x, rfl, hx⟩
    · exact ⟨m, c, rfl, by simp [List.getElem?_set, hlm, hm], hc⟩
  · exact ⟨m, c, rfl, hm, hc⟩

/-- A read after a write: the written integer at the same place, else the element before. -/
theorem elem_setV (μ : Store) (l m : Nat) (i j x : Int) :
    (l = m ∧ i = j ∧ 0 ≤ i ∧ i < μ.alen (.arr l) →
      (setV μ (.arr l) (.int i) (.int x)).2.elem (.arr m) j = x) ∧
    (¬ (l = m ∧ i = j) → 0 ≤ j →
      (setV μ (.arr l) (.int i) (.int x)).2.elem (.arr m) j = μ.elem (.arr m) j) := by
  simp only [setV, Store.elem, Store.alen, Store.cells]
  cases h : μ[l]? with
  | none =>
    refine ⟨fun ⟨rfl, _, _, hi⟩ => by simp [h] at hi; omega, fun _ _ => rfl⟩
  | some c =>
    simp only
    constructor
    · rintro ⟨rfl, rfl, h0, hi⟩
      simp only [h, Option.getD_some] at hi
      simp [h0, hi, List.getElem?_set, h, Int.toNat_lt h0 |>.mpr hi]
    · intro hne hj
      by_cases hok : 0 ≤ i ∧ i < c.length
      · simp only [hok, and_self, ite_true]
        by_cases hlm : l = m
        · subst hlm
          have hij : i.toNat ≠ j.toNat := by omega
          simp [h, List.getElem?_set, hij]
        · simp [List.getElem?_set, hlm]
      · simp only [hok, ite_false]


/-- A read after a write at a valid index `j`: either the write was there and gave `x`, or the
    read is the one before. A disjunction that `omega` can use. -/
theorem elem_setV_cases (μ : Store) (l m : Nat) (i j x : Int) : 0 ≤ j →
    (l = m ∧ i = j ∧ i < μ.alen (.arr l) ∧ (setV μ (.arr l) (.int i) (.int x)).2.elem (.arr m) j = x) ∨
    (¬ (l = m ∧ i = j ∧ i < μ.alen (.arr l)) ∧
      (setV μ (.arr l) (.int i) (.int x)).2.elem (.arr m) j = μ.elem (.arr m) j) := by
  intro hj
  by_cases hc : l = m ∧ i = j ∧ i < μ.alen (.arr l)
  · exact .inl ⟨hc.1, hc.2.1, hc.2.2, (elem_setV μ l m i j x).1 ⟨hc.1, hc.2.1, by omega, hc.2.2⟩⟩
  · refine .inr ⟨hc, ?_⟩
    by_cases hd : l = m ∧ i = j
    · obtain ⟨rfl, rfl⟩ := hd
      have hi : ¬ i < μ.alen (.arr l) := fun hi => hc ⟨rfl, rfl, hi⟩
      simp only [setV, Store.alen, Store.cells] at hi ⊢
      cases h : μ[l]? with
      | none => rfl
      | some c =>
        simp only [h, Option.getD_some] at hi
        simp only
        rw [if_neg (by omega)]
    · exact (elem_setV μ l m i j x).2 hd hj

/-- `simp` with the lemmas of `store_simp`. -/
macro "store_simp_lemmas" : tactic =>
  `(tactic| simp only [allocV_int, setV_append_right, setV_cons_zero, setV_cons_succ,
    getV_append_right, elem_append_right, alen_append_right, elemsIn_append_right, alen_setV,
    cells_cons_zero, cells_cons_succ, elem_cons, alen_cons, elemsIn_cons_zero, elemsIn_cons_succ,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.mem_cons, List.not_mem_nil,
    List.length_append, List.length_cons, List.length_nil, List.append_assoc, List.cons_append,
    List.nil_append, List.replicate_succ, List.replicate_zero, List.set_cons_succ,
    List.set_cons_zero, Option.getD_some, forall_eq_or_imp, Value.int.injEq, exists_eq_left',
    Nat.le_add_right, Nat.le_refl, Nat.add_sub_cancel_left, Nat.sub_self, Nat.reduceAdd,
    Int.reduceAdd, Int.reduceTMod, Int.reduceMod, Int.reduceToNat, Int.reduceLE, Int.reduceLT,
    Int.cast_ofNat_Int, true_and, and_true, and_self, ↓reduceIte] at *)

open Lean Meta Elab Tactic in
/-- Compute the store after allocations and writes to what they create, and the reads of what
    comes after a prefix: `μ` written then read becomes `μ ++ [c₁, ...]`. Fails at once if the
    goal and its hypotheses have no operation on a store or a list. -/
elab "store_simp" : tactic => withMainContext do
  let ops := [``allocV, ``setV, ``getV, ``Store.cells, ``Store.alen, ``Store.elem,
    ``Store.elemsIn, ``GetElem?.getElem?]
  let mut es := #[← instantiateMVars (← getMainTarget)]
  for d in ← getLCtx do
    if !d.isImplementationDetail then es := es.push (← instantiateMVars d.type)
  unless es.any (fun e => (e.find? fun s => ops.any s.isConstOf).isSome) do
    throwError "no operation on a store"
  evalTactic (← `(tactic| store_simp_lemmas))

open Lean Meta Elab Tactic in
/-- The facts that `omega` needs on the terms that it treats as unknowns, from the goal and its
    hypotheses: `tdiv_bound a b` for each `Int.tdiv a b`, `tmod_facts a b` for each
    `Int.tmod a b`, `elem_congr` for each two reads `Store.elem μ a i` and
    `Store.elem μ a j`, and `elem_setV_cases` for each read after a write. -/
elab "div_facts" : tactic => withMainContext do
  let mut es := #[← instantiateMVars (← getMainTarget)]
  for d in ← getLCtx do
    if !d.isImplementationDetail then es := es.push (← instantiateMVars d.type)
  for (op, fact) in [(``Int.tdiv, ``Diva.tdiv_bound), (``Int.tmod, ``Diva.tmod_facts)] do
    for e in es.toList.flatMap (opApps op 2) do
      let (_, g) ← (← getMainGoal).note `hdiv (mkAppN (mkConst fact) #[e.appFn!.appArg!, e.appArg!])
      replaceMainGoal [g]
  -- two reads `Store.elem μ a i` and `Store.elem μ a j` of the same array
  let reads := (es.toList.flatMap (opApps ``Store.elem 3)).eraseDups
  for (r, k) in reads.zipIdx do
    for s in reads.drop (k + 1) do
      if r.appFn! == s.appFn! then
        let args := r.getAppArgs
        let (_, g) ← (← getMainGoal).note `helem
          (mkAppN (mkConst ``Diva.elem_congr) #[args[0]!, args[1]!, args[2]!, s.appArg!])
        replaceMainGoal [g]
  -- a read after a write, then the read before it
  let mut todo := reads
  repeat
    let r :: rest := todo | break
    todo := rest
    let args := r.getAppArgs
    let s := args[0]!
    unless s.isAppOfArity ``Prod.snd 3 && s.appArg!.isAppOfArity ``setV 4 do continue
    let w := s.appArg!.getAppArgs
    unless w[1]!.isAppOfArity ``Value.arr 1 && w[2]!.isAppOfArity ``Value.int 1 &&
      w[3]!.isAppOfArity ``Value.int 1 && args[1]!.isAppOfArity ``Value.arr 1 do continue
    let (_, g) ← (← getMainGoal).note `helem (mkAppN (mkConst ``Diva.elem_setV_cases)
      #[w[0]!, w[1]!.appArg!, args[1]!.appArg!, w[2]!.appArg!, args[2]!, w[3]!.appArg!])
    replaceMainGoal [g]
    evalTactic (← `(tactic| try rw [alen_setV] at $(mkIdent `helem):ident))
    todo := todo ++ [mkAppN (mkConst ``Store.elem) #[w[0]!, args[1]!, args[2]!]]

/-- A store is a frame of itself. -/
theorem frame_refl (μ : Store) (ws : List Value) : μ.frame μ ws := by
  unfold Store.frame
  exact ⟨Nat.le_refl _, fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩

/-- Adding arrays at the end keeps a frame. -/
theorem frame_append {μ μ₁ : Store} {ws : List Value} (h : μ.frame μ₁ ws) (r : Store) :
    μ.frame (μ₁ ++ r) ws := by
  unfold Store.frame at h ⊢
  obtain ⟨hlen, h⟩ := h
  refine ⟨by simp; omega, fun l hl => ?_⟩
  have hl₁ : l < μ₁.length := by omega
  rw [List.getElem?_append_left hl₁]
  exact h l hl

/-- A call that keeps a prefix keeps a frame. -/
theorem frame_prefix {μ μ₁ μ₂ : Store} {ws : List Value} (h : μ.frame μ₁ ws) (hp : μ₁ <+: μ₂) :
    μ.frame μ₂ ws := by
  obtain ⟨r, rfl⟩ := hp
  exact frame_append h r

/-- An allocation keeps a frame. -/
theorem frame_allocV {μ μ₁ : Store} {ws : List Value} (h : μ.frame μ₁ ws) (n v : Value) :
    μ.frame (allocV μ₁ n v).2 ws := by
  cases n <;> simp only [allocV] <;> try exact h
  split
  · exact h
  · exact frame_append h _

/-- A write to an array of `ws`, or to an array made since `μ`, keeps a frame. -/
theorem frame_setV {μ μ₁ : Store} {ws : List Value} (h : μ.frame μ₁ ws) (a i v : Value)
    (ha : ∀ l, a = .arr l → l < μ.length → .arr l ∈ ws) : μ.frame (setV μ₁ a i v).2 ws := by
  cases a <;> cases i <;> simp only [setV] <;> try exact h
  rename_i k i
  cases hk : μ₁[k]? <;> simp only <;> try exact h
  rename_i c
  split <;> try exact h
  unfold Store.frame at h ⊢
  obtain ⟨hlen, h⟩ := h
  refine ⟨by simp; omega, fun l hl => ?_⟩
  by_cases hkl : k = l
  · subst hkl
    have hw := ha k rfl hl
    refine ⟨fun _ => ?_, fun hn => absurd hw hn⟩
    rw [← (h k hl).1 hw]
    simp [hk]
  · rw [List.getElem?_set_ne hkl]
    exact h l hl

/-- Two frames make one, if each array that the second writes is one of the first. -/
theorem frame_trans {μ μ₁ μ₂ : Store} {ws ws₂ : List Value} (h₁ : μ.frame μ₁ ws)
    (h₂ : μ₁.frame μ₂ ws₂) (hs : ∀ l, Value.arr l ∈ ws₂ → l < μ.length → .arr l ∈ ws) :
    μ.frame μ₂ ws := by
  unfold Store.frame at h₁ h₂ ⊢
  obtain ⟨hlen₁, h₁⟩ := h₁
  obtain ⟨hlen₂, h₂⟩ := h₂
  refine ⟨by omega, fun l hl => ⟨fun hw => ?_, fun hn => ?_⟩⟩
  · have hl₁ : l < μ₁.length := by omega
    by_cases hw₂ : Value.arr l ∈ ws₂
    · rw [(h₂ l hl₁).1 hw₂, (h₁ l hl).1 hw]
    · rw [(h₂ l hl₁).2 hw₂, (h₁ l hl).1 hw]
  · have hl₁ : l < μ₁.length := by omega
    have hn₂ : Value.arr l ∉ ws₂ := fun hw₂ => hn (hs l hw₂ hl)
    rw [(h₂ l hl₁).2 hn₂, (h₁ l hl).2 hn]

/-- An array of a fact `Store.elemsIn` is in the store. -/
theorem elemsIn_lt {μ : Store} {l : Nat} {p : Int → Prop} (he : μ.elemsIn (.arr l) p) :
    l < μ.length := by
  unfold Store.elemsIn at he
  obtain ⟨_, c, h, hl, _⟩ := he
  cases h
  exact (List.getElem?_eq_some_iff.mp hl).1

/-- An array of `μ` that isn't written has the same cells after. -/
theorem frame_cells {μ μ' : Store} {ws : List Value} (h : μ.frame μ' ws) {l : Nat}
    (hl : l < μ.length) (hn : Value.arr l ∉ ws) : μ'.cells (.arr l) = μ.cells (.arr l) := by
  unfold Store.frame at h
  simp [Store.cells, (h.2 l hl).2 hn]

/-- A frame only adds arrays. -/
theorem frame_length {μ μ' : Store} {ws : List Value} (h : μ.frame μ' ws) :
    μ.length ≤ μ'.length := by
  unfold Store.frame at h
  exact h.1

/-- An array of `μ` keeps its length. -/
theorem frame_alen {μ μ' : Store} {ws : List Value} (h : μ.frame μ' ws) {l : Nat}
    (hl : l < μ.length) : μ'.alen (.arr l) = μ.alen (.arr l) := by
  unfold Store.frame at h
  by_cases hw : Value.arr l ∈ ws
  · have := (h.2 l hl).1 hw
    simp only [Store.alen, Store.cells]
    cases h1 : μ'[l]? <;> cases h2 : μ[l]? <;> simp_all
  · simp [Store.alen, Store.cells, (h.2 l hl).2 hw]

/-- An array of `μ` that isn't written reads the same after. -/
theorem frame_getV {μ μ' : Store} {ws : List Value} (h : μ.frame μ' ws) {l : Nat}
    (hl : l < μ.length) (hn : Value.arr l ∉ ws) (i : Value) : getV μ' (.arr l) i = getV μ (.arr l) i := by
  unfold Store.frame at h
  cases i <;> simp [getV, (h.2 l hl).2 hn]

/-- The elements of an array of `μ` that isn't written are the same after. -/
theorem frame_elem {μ μ' : Store} {ws : List Value} (h : μ.frame μ' ws) {l : Nat}
    (hl : l < μ.length) (hn : Value.arr l ∉ ws) : μ'.elem (.arr l) = μ.elem (.arr l) := by
  funext i; simp only [Store.elem, frame_cells h hl hn]

/-- A fact on the elements of an array of `μ` that isn't written holds after. -/
theorem frame_elemsIn {μ μ' : Store} {ws : List Value} (h : μ.frame μ' ws) {l : Nat}
    (hl : l < μ.length) (hn : Value.arr l ∉ ws) : μ'.elemsIn (.arr l) = μ.elemsIn (.arr l) := by
  unfold Store.frame at h
  funext p
  unfold Store.elemsIn
  simp [(h.2 l hl).2 hn]

/-- A write keeps the number of cells of the store. -/
theorem length_setV (μ : Store) (a i v : Value) : (setV μ a i v).2.length = μ.length := by
  cases a <;> cases i <;> simp only [setV]
  rename_i l i
  cases μ[l]? <;> simp only
  split <;> simp


/-- Prove `μ₀ <+: μ`, where `μ` is `μ₀` after allocations, writes to what they create, and
    calls that keep a prefix (`intro_prefix`). -/
macro "store_prefix" : tactic =>
  `(tactic| (show List.IsPrefix _ _; (repeat' (first
    | assumption | exact List.prefix_refl _
    | refine List.IsPrefix.trans ?_ (List.prefix_append _ _)
    | refine prefix_allocV ?_ _ _ | refine prefix_refV ?_ _
    | refine prefix_setV ?_ ?_ _ _ | refine prefix_assignV ?_ ?_ _
    | (intro _ hl; simp only [Value.arr.injEq, Value.ref.injEq] at hl; subst hl; simp; omega))); done))

/-- Prove `Store.frame μ μ' ws`: `μ'` is `μ` after allocations, writes to the arrays of `ws`
    or to what they create, and calls whose frames fit in `ws`. -/
macro "store_frame" : tactic =>
  `(tactic| (show Store.frame _ _ _; (repeat' (first
        | exact frame_refl _ _
        | refine frame_trans ?_ (by assumption) ?_
        | refine frame_prefix ?_ (by assumption)
        | refine frame_append ?_ _ | refine frame_allocV ?_ _ _
        | refine frame_setV ?_ _ _ _ ?_
        | (intro _ hw hl; simp only [Value.arr.injEq, List.mem_cons, List.not_mem_nil, or_false,
            reduceCtorEq, false_or] at hw ⊢; omega))); done))

open Lean Meta Elab Tactic in
/-- Each array `a` of a fact `Store.elemsIn μ a p`, where `a` is a name, becomes `.arr l`,
    with the fact `l < μ.length`: writes to different arrays are then different addresses.
    Fails if there is no such fact. -/
elab "subst_arrays" : tactic => withMainContext do
  let some h ← (do
    for d in ← getLCtx do
      let t ← instantiateMVars d.type
      if !d.isImplementationDetail && t.isAppOfArity ``Store.elemsIn 3 && t.appFn!.appArg!.isFVar then
        return some d.fvarId
    return none) | throwError "no array to substitute"
  let hId := mkIdent (← h.getUserName)
  evalTactic (← `(tactic| (obtain ⟨l, hl⟩ := elemsIn_arr $hId; subst hl; have hlt := elemsIn_lt $hId)))

/-- Prove `Store.elemsIn μ a p`, where `μ` is a store with this fact after writes of integers
    that satisfy `p`, or after allocations. -/
macro "store_elems" : tactic =>
  `(tactic| (show Store.elemsIn _ _ _; (repeat' (first
    | assumption
    | refine elemsIn_setV ?_ _ _ (by first | assumption | ((try simp only [isSInt, isUInt,
        isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64] at *); omega))
    | refine elemsIn_append ?_ _)); done))

/-- `omega` with `div_facts`, after the goals that a small `simp` proves: `p ∨ True`, a field
    of a record written out, a prefix. A read or a write in bounds is a goal on the length. If
    `omega` fails, `simp` first, with the hypotheses as rewrite rules: a `requires` such as
    `0 <= i < 3` shows that an index in the store is in bounds. Then `simp_all`, which also
    rewrites the hypotheses with each other: `μ'[0]? = μ[0]?` and `μ[0]? = some [.int x]`
    give what `μ'` holds. Then `simp_all` with the reads and writes
    of references, such as `derefV`, and the equations `x = t` it gives are substituted. If all
    fail, `omega` again, for its error message. -/
macro "omega_store" : tactic =>
  `(tactic| first
    | (simp only [or_true, true_or, List.prefix_append, List.prefix_refl, fieldV, Value.elems,
        Outcome.isOk, List.getElem?_cons_zero, List.getElem?_cons_succ]; done)
    | store_frame | store_elems | (div_facts; omega)
    | (simp only [getV_isOk, setV_isOk, alen_setV]; div_facts; omega)
    | (simp [*] <;> div_facts <;> omega) |
    (simp_all <;> div_facts <;> omega) |
    (simp_all [Outcome.isOk, refV, derefV, assignV, allocV, getV, setV, lenV,
      payloadV, fieldV, setFieldV, Value.elems, Store.alen, Store.cells, Store.elem,
      Store.elemsIn] <;> (try subst_vars) <;>
      (try simp only [Value.isInt]) <;> div_facts <;> omega) |
    (simp [getV_isOk, setV_isOk, alen_setV, *] <;> div_facts <;> omega) | (div_facts; omega))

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
  -- `{a, ...} = {b, ...} → p` becomes `a = b → ... → p`, so that each part is substituted
  if ty.appFn!.appArg!.isAppOf ``Value.record && ty.appArg!.isAppOf ``Value.record then
    evalTactic (← `(tactic| simp only [Value.record.injEq, List.cons.injEq, and_true, and_imp]))
    return
  -- `.int a = .int b` becomes `a = b`, so that `subst` can use it
  evalTactic (← `(tactic|
    (intro h; (try simp only [Value.int.injEq, Value.record.injEq, List.cons.injEq] at h);
     (try subst h); try simp only
     [Value.isProperList, Value.isInt, Value.allInts, Bool.and_eq_true, Value.length,
     Value.lengthNat, Value.cons.injEq, Value.int.injEq, Value.record.injEq, List.cons.injEq,
     reduceCtorEq, not_false_eq_true, not_true_eq_false, true_implies, false_implies, and_imp,
     implies_true])))
open Lean Meta Elab Tactic in
/-- Introduce a hypothesis `getV μ a (.int i) = .ok v`, a read of an array `a` whose elements
    a fact `Store.elemsIn μ a p` describes. `v` becomes `.int (Store.elem μ a i)`, with the
    fact `p` on it (`getV_ok_elem`). Fails on any other hypothesis. -/
elab "intro_elem" : tactic => withMainContext do
  let .forallE _ ty _ _ := ← whnfR (← getMainTarget) | throwError "no hypothesis to introduce"
  let some (_, lhs, _) := (← instantiateMVars ty).eq? | throwError "not a read of an array"
  unless lhs.isAppOfArity ``getV 3 do throwError "not a read of an array"
  let (μ, a) := (lhs.appFn!.appFn!.appArg!, lhs.appFn!.appArg!)
  let mut fact := none
  for d in ← getLCtx do
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``Store.elemsIn 3 && t.appFn!.appFn!.appArg! == μ && t.appFn!.appArg! == a then
      fact := some d.fvarId
  let some hp := fact | throwError "no fact on the elements of the array"
  let (h, g) ← (← getMainGoal).intro1
  let g ← g.withContext do
    let (_, g) ← g.note `helem (← mkAppM ``getV_ok_elem #[.fvar hp, .fvar h])
    return g
  replaceMainGoal [g]
  evalTactic (← `(tactic| (obtain ⟨rfl, _⟩ := $(mkIdent `helem); try simp only
    [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32,
     isUInt64, Value.isInt] at *)))

open Lean Meta Elab Tactic in
/-- Introduce a hypothesis `μ <+: μ'`, such as the store after a call of a function that writes
    only what it creates (`Spec.growsOnly`). `μ'` becomes `μ ++ rest`, and each fact
    `Store.elemsIn μ a p` gives the same fact, `Store.elem` and `Store.alen` of `a` in
    `μ ++ rest`. Fails on any other hypothesis. -/
elab "intro_prefix" : tactic => withMainContext do
  let .forallE _ ty _ _ := ← whnfR (← getMainTarget) | throwError "no hypothesis to introduce"
  unless (← instantiateMVars ty).isAppOfArity ``List.IsPrefix 3 do throwError "not a prefix"
  let (h, g) ← (← getMainGoal).intro1
  let #[sub] ← g.cases h | throwError "not a prefix"
  let some rest := sub.fields[0]? | throwError "not a prefix"
  let some heq := sub.fields[1]? | throwError "not a prefix"
  let g ← (try subst sub.mvarId heq.fvarId! catch _ => pure sub.mvarId)
  let g ← g.withContext do
    let mut g := g
    for d in ← getLCtx do
      let t ← instantiateMVars d.type
      if t.isAppOfArity ``Store.elemsIn 3 then
        for lem in [``elemsIn_append, ``elem_append, ``alen_append] do
          let pf ← mkAppM lem #[d.toExpr, rest]
          -- only the facts on the prefix `μ`: the others don't type check
          if let some (_, g') ← (observing? (g.note `hprefix pf)) then g := g'
    return g
  replaceMainGoal [g]

/-- The addresses `l` of the arrays `.arr l` in `e`. -/
partial def arrAddrs (e : Lean.Expr) : List Lean.Expr :=
  if e.isAppOfArity ``Value.arr 1 then [e.appArg!]
  else match e with
    | .app f a => arrAddrs f ++ arrAddrs a
    | .lam _ t b _ | .forallE _ t b _ => arrAddrs t ++ (if b.hasLooseBVars then [] else arrAddrs b)
    | .mdata _ b => arrAddrs b
    | _ => []

open Lean Meta Elab Tactic in
/-- Prove the goal `g` with `tac`, or give `false`. -/
def proves (g : MVarId) (tac : TacticM Unit) : TacticM Bool := do
  try
    let gs ← Tactic.run g tac
    return gs.isEmpty
  catch _ => return false

open Lean Meta Elab Tactic in
/-- For each hypothesis `Store.frame μ μ' ws`, the fact `μ.length ≤ μ'.length`. -/
elab "frame_lengths" : tactic => withMainContext do
  for d in ← getLCtx do
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Store.frame 3 then
      let (_, g) ← (← getMainGoal).note `hlen (← mkAppM ``frame_length #[.fvar d.fvarId])
      replaceMainGoal [g]

open Lean Meta Elab Tactic in
/-- Use a hypothesis `h : Store.frame μ μ' ws`. Each array `.arr l` of the goal that `μ` holds
    is as long in `μ'`, and if it isn't in `ws`, its reads in `μ'` become reads in `μ`. -/
def useFrame (h : FVarId) (μ : Lean.Expr) : TacticM Unit := do
  let g ← getMainGoal
  let addrs ← g.withContext do
    let mut es := arrAddrs (← instantiateMVars (← g.getType))
    for d in ← getLCtx do
      if !d.isImplementationDetail then es := es ++ arrAddrs (← instantiateMVars d.type)
    return es.eraseDups
  let inStore ← `(tactic|
    first
    | omega
    | (frame_lengths; (try simp only [allocV_int, List.length_append, List.length_cons,
        List.length_nil, List.length_replicate, length_setV, Int.reduceLE] at *); omega))
  let notIn ← `(tactic|
    (simp only [List.mem_cons, Value.arr.injEq, List.not_mem_nil, or_false, not_or, reduceCtorEq,
       not_false_eq_true, and_true, true_and]; omega))
  let mut names : Array Ident := #[]
  for e in addrs do
    let g ← getMainGoal
    let pfs ← g.withContext do
      let hl ← mkFreshExprMVar (← mkAppM ``LT.lt #[e, ← mkAppM ``List.length #[μ]])
      unless ← proves hl.mvarId! (evalTactic inStore) do return []
      let mut pfs := [← mkAppM ``frame_alen #[.fvar h, hl]]
      let get ← mkAppOptM ``frame_getV #[none, none, none, some (.fvar h), none, some hl]
      let .forallE _ hnTy _ _ ← whnf (← inferType get) | return pfs
      let hn ← mkFreshExprMVar hnTy
      if ← proves hn.mvarId! (evalTactic notIn) then
        for n in [``frame_getV, ``frame_elem, ``frame_elemsIn] do
          pfs := pfs ++ [← mkAppOptM n #[none, none, none, some (.fvar h), none, some hl, some hn]]
      return pfs
    for pf in pfs do
      let n := mkIdent (Name.mkSimple s!"hframe{names.size}")
      let (_, g) ← (← getMainGoal).note n.getId pf
      replaceMainGoal [g]
      names := names.push n
  for n in names do
    evalTactic (← `(tactic| try simp only [$n:ident] at *))
  for n in names do
    evalTactic (← `(tactic| clear $n:ident))

open Lean Meta Elab Tactic in
/-- Use each hypothesis `Store.frame μ μ' ws` with `ws ≠ []` (`useFrame`), the latest first, so
    that reads go back through each call. A goal that a read or write is in bounds becomes a
    goal on the length first. -/
elab "use_frames" : tactic => withMainContext do
  let mut frames := []
  for d in (← getLCtx).decls.toList.reduceOption.reverse do
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Store.frame 3 && !ty.appArg!.isAppOf ``List.nil then
      frames := frames ++ [(d.fvarId, ty.appFn!.appFn!.appArg!)]
  if frames.isEmpty then return
  evalTactic (← `(tactic| try simp only [getV_isOk, setV_isOk]))
  for (h, μ) in frames do
    useFrame h μ

open Lean Meta Elab Tactic in
/-- Introduce a hypothesis that an operation on the store gives a value, such as
    `derefV μ r = .ok v` or `getV μ a i = .ok v`. Compute the operation with `simp` and the
    hypotheses before (frames first: `use_frames`), and substitute the value it gives. Fails
    on any other hypothesis. The proofs by `vc` of code with references and arrays give such
    hypotheses. -/
elab "intro_cell" : tactic => withMainContext do
  let .forallE _ ty _ _ := ← whnfR (← getMainTarget) | throwError "no hypothesis to introduce"
  let ty ← instantiateMVars ty
  unless ty.isAppOfArity ``Eq 3 && ty.appFn!.appFn!.appArg!.isConstOf ``Outcome do
    throwError "not an outcome"
  evalTactic (← `(tactic|
    ((try use_frames); intro h; (try store_simp); (try simp [refV, derefV, assignV, allocV, getV, setV, lenV,
       payloadV, fieldV, setFieldV, Value.elems, *] at h); (try subst h);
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
    back in the goal if `q` is a read of the store, a `∧`, an `∃` or a prefix. `h` is removed
    if `¬ p` is. If neither is, the goal is split by cases on `p`. Also gives whether a fact
    went back in the goal. `none` if there is no such `h`. -/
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
    -- a read of the store, a `∧`, an `∃` or a prefix goes back in the goal, for
    -- `intro_cell`, `intro_and`, `intro_exists` or `intro_prefix`
    let isCell := q.isAppOfArity ``Eq 3 && q.appFn!.appFn!.appArg!.isConstOf ``Outcome
    let back := isCell || q.isAppOfArity ``And 2 || q.isAppOf ``Exists ||
      q.isAppOfArity ``List.IsPrefix 3
    if !back then return some ([g], false)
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
    their lengths, and `::` or records on both sides of an equality. The equalities of
    records give one equality per field, which are substituted too. Fails if there is
    nothing to substitute. -/
elab "subst_values" : tactic => do
  let some g ← substValues (← getMainGoal) | throwError "no equality of values"
  replaceMainGoal [g]
  evalTactic (← `(tactic| try simp only [Value.isProperList, Value.isInt, Value.allInts,
    Bool.and_eq_true, Value.length, Value.lengthNat, Value.cons.injEq, Value.int.injEq,
    Value.record.injEq, List.cons.injEq,
    reduceCtorEq, not_false_eq_true, not_true_eq_false, true_implies, false_implies, and_imp,
    implies_true] at *))
  let g ← (← getMainGoal).casesAnd
  replaceMainGoal [(← substValues g).getD g]

/-- Introduce the hypotheses and split each `∧` of the goal, as `split_omega` does. -/
macro "intro_all" : tactic =>
  `(tactic| repeat' (first
      | intro_store | intro_value | intro_elem | intro_cell | intro_prefix | intro_exists
      | use_eqs
      | intro_and | (intro)
      | (apply And.intro)))

/-- Prove a goal of integer arithmetic made of `∧`, `→` and `∀`, such as a `Vc` formula: introduce, split each `∧` (in every goal: `repeat'`), use the guards
    (`use_guards`, and introduce what it frees), substitute the equalities of values (`subst_values`) and the equations
    `x = t` (`subst_vars`), and run `omega`. Stores made by the program are computed first
    (`store_simp`), and the equations this gives are substituted.
    Each division and remainder gets facts from `div_facts`. A fact about the store
    simplifies the goal (`intro_store`). A hypothesis `∃ x, p` gives `x` and `p`
    (`intro_exists`). A goal `∃ x, x = t ∧ p` is `p` with `t` (`use_eqs`), also once the
    substitutions give `t`.
    A read of a reference is computed (`intro_cell`). A hypothesis `p ∧ q` is split
    (`intro_and`).
    If `omega_store` fails, the argument of a constructor and the fields of a record are
    computed, again as long as this changes the goal, and it runs again.
    If all fail, `omega` again, for its error message. -/
macro "split_omega" : tactic =>
  `(tactic| intro_all <;>
    (repeat' (use_guards <;> intro_all)) <;> (try (subst_values <;> (try use_eqs))) <;>
    (try subst_vars) <;>
    (repeat' subst_arrays) <;> (try use_frames) <;>
    (try (store_simp <;> (try simp only [Outcome.ok.injEq, Value.int.injEq] at *) <;>
      (try subst_values) <;> (try subst_vars))) <;>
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
