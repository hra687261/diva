import Diva.AbsInt.ItvSound

/-!
# Unions of intervals (proved)

An `ItvUnion` is an interval, its `hull`, with holes, its `gaps`. It describes the integers
of the hull that are in no gap. After `x ≠ 0`, `x` is `[-∞, -1] ∪ [1, +∞]`: the hull
`[-∞, +∞]` with the gap `[0, 0]`.

Gaps come from `assumeNe`, `meet`, and `join` of two intervals apart: `x < 0 || x > 10`
gives `[-∞, -1] ∪ [11, +∞]`. `join` and `widen` keep a gap of one side only if no integer of
the other side is in it. `widen` adds no gaps and keeps only gaps of its first side, so a
chain of widenings ends. Arithmetic uses the hulls.
-/

namespace Diva.AbsInt

/-- The integers of `hull` that are in none of the `gaps`. The gap `(a, b)` is the
    integers from `a` to `b`. -/
structure ItvUnion where
  hull : Itv
  gaps : List (Int × Int)
  deriving DecidableEq, Repr, Inhabited

namespace ItvUnion

open Bound

/-- `n` is in the gap `g`. -/
def inGap (n : Int) (g : Int × Int) : Bool := decide (g.1 ≤ n) && decide (n ≤ g.2)

def mem (u : ItvUnion) (n : Int) : Prop := u.hull.mem n ∧ ∀ g ∈ u.gaps, inGap n g = false

def ofItv (i : Itv) : ItvUnion := ⟨i, []⟩

/-- The gap `g` as an interval. -/
def gapItv (g : Int × Int) : Itv := .range (fin g.1) (fin g.2)

/-- No integer of `u` is in the gap `g`: `g` is outside the hull of `u`, or inside one of
    the gaps of `u`. -/
def outside (u : ItvUnion) (g : Int × Int) : Bool :=
  (gapItv g).meet u.hull == .bot || u.gaps.any fun h => decide (h.1 ≤ g.1) && decide (g.2 ≤ h.2)

/-- `i` with its lower end moved past the gap of `gs` that holds it, if one does. -/
def trimLo (gs : List (Int × Int)) (i : Itv) : Itv :=
  match i with
  | .range (fin lo) _ =>
    match gs.find? (inGap lo) with
    | some g => i.meet (.range (fin (g.2 + 1)) posInf)
    | none => i
  | _ => i

/-- `i` with its upper end moved past the gap of `gs` that holds it, if one does. -/
def trimHi (gs : List (Int × Int)) (i : Itv) : Itv :=
  match i with
  | .range _ (fin hi) =>
    match gs.find? (inGap hi) with
    | some g => i.meet (.range negInf (fin (g.1 - 1)))
    | none => i
  | _ => i

/-- `i` with its ends moved out of the gaps `gs`. Each step moves each end past at most
    one gap, so there is one step per gap. -/
def trim (gs : List (Int × Int)) (i : Itv) : Itv :=
  Nat.repeat (fun j => trimHi gs (trimLo gs j)) gs.length i

/-- `u` with the ends of its hull out of its gaps, and without the gaps outside its hull. -/
def norm (u : ItvUnion) : ItvUnion :=
  let h := trim u.gaps u.hull
  ⟨h, u.gaps.filter fun g => (gapItv g).meet h != .bot⟩

def top : ItvUnion := ofItv Itv.top
def bot : ItvUnion := ofItv Itv.bot
def const (n : Int) : ItvUnion := ofItv (Itv.singleton n)
def asConst (u : ItvUnion) : Option Int := u.hull.asConst

/-- Inclusion: the hull of `a` is in that of `b`, and no integer of `a` is in a gap of `b`. -/
def leq (a b : ItvUnion) : Bool := a.hull.leq b.hull && b.gaps.all (outside a)

/-- The integers after the end of `a` and before the start of `b`, as a gap, if there are any. -/
def between (a b : Itv) : List (Int × Int) :=
  match a, b with
  | .range _ (fin hi), .range (fin lo) _ => if hi + 1 < lo then [(hi + 1, lo - 1)] else []
  | _, _ => []

/-- The gaps of `a` and of `b` that hold no integer of the other side, and the integers
    between the two hulls if they are apart: `[0, 2] ⊔ [8, 9]` has the gap `[3, 7]`. -/
def join (a b : ItvUnion) : ItvUnion :=
  ⟨a.hull.join b.hull,
   (a.gaps.filter (outside b) ++ b.gaps.filter fun g => outside a g && !a.gaps.contains g) ++
     (between a.hull b.hull ++ between b.hull a.hull)⟩

def meet (a b : ItvUnion) : ItvUnion := norm ⟨a.hull.meet b.hull, a.gaps ++ b.gaps⟩

/-- The gaps of `a` that hold no integer of `b`. -/
def widen (a b : ItvUnion) : ItvUnion := ⟨a.hull.widen b.hull, a.gaps.filter (outside b)⟩

/-- `widen`, with the thresholds `ts` for the hull (`Itv.widenWith`). -/
def widenWith (ts : List Int) (a b : ItvUnion) : ItvUnion :=
  ⟨a.hull.widenWith ts b.hull, a.gaps.filter (outside b)⟩

/-- Narrowing of the hull, with the thresholds `ts` (`Itv.narrow`). The gaps are those of `a`, or those of `b` if `a`
    has none: the gaps change at most once, so narrowing ends. -/
def narrow (ts : List Int) (a b : ItvUnion) : ItvUnion :=
  norm ⟨a.hull.narrow ts b.hull, if a.gaps.isEmpty then b.gaps else a.gaps⟩

/-- The gap `g` moved by `k`. -/
def shift (k : Int) (g : Int × Int) : Int × Int := (g.1 + k, g.2 + k)

/-- The integers `k - n` for `n` in the gap `g`. -/
def flip (k : Int) (g : Int × Int) : Int × Int := (k - g.2, k - g.1)

/-- With a constant on one side, the gaps of the other side move with it. -/
def add (a b : ItvUnion) : ItvUnion :=
  match a.asConst, b.asConst with
  | some k, _ => ⟨a.hull.add b.hull, b.gaps.map (shift k)⟩
  | none, some k => ⟨a.hull.add b.hull, a.gaps.map (shift k)⟩
  | none, none => ofItv (a.hull.add b.hull)

/-- With a constant on one side, the gaps of the other side move with it: `0 - b` has the gaps
    of `b`, flipped. -/
def sub (a b : ItvUnion) : ItvUnion :=
  match a.asConst, b.asConst with
  | some k, _ => ⟨a.hull.sub b.hull, b.gaps.map (flip k)⟩
  | none, some k => ⟨a.hull.sub b.hull, a.gaps.map (shift (-k))⟩
  | none, none => ofItv (a.hull.sub b.hull)
def mul (a b : ItvUnion) : ItvUnion := ofItv (a.hull.mul b.hull)
/-- The divisor is not `0` when the division gives a value. So `a` is divided by the
    negative part of `b` and by its positive part, apart: `b` in `[-∞, -1] ∪ [1, +∞]`
    gives a bounded result. -/
def div (a b : ItvUnion) : ItvUnion :=
  let neg := a.hull.div (b.hull.meet (.range negInf (fin (-1))))
  let pos := a.hull.div (b.hull.meet (.range (fin 1) posInf))
  ofItv (neg.join pos)
def mod (a b : ItvUnion) : ItvUnion := ofItv (a.hull.mod b.hull)

/-- A bit operation `op` of `Itv`, on the hulls. -/
def bitOp (op : Itv → Itv → Itv) (a b : ItvUnion) : ItvUnion := ofItv (op a.hull b.hull)

def cmpLt (a b : ItvUnion) : Bool × Bool := a.hull.cmpLt b.hull
def cmpLe (a b : ItvUnion) : Bool × Bool := a.hull.cmpLe b.hull

/-- One side is a constant that is in a gap of the other side: they can't be equal. -/
def apart (a b : ItvUnion) : Bool :=
  (b.asConst.any fun k => a.gaps.any (inGap k)) || (a.asConst.any fun k => b.gaps.any (inGap k))

def cmpEq (a b : ItvUnion) : Bool × Bool :=
  let r := a.hull.cmpEq b.hull
  (r.1 && !apart a b, r.2)

def assumeLt (a b : ItvUnion) : ItvUnion × ItvUnion :=
  let p := a.hull.assumeLt b.hull
  (norm ⟨p.1, a.gaps⟩, norm ⟨p.2, b.gaps⟩)

def assumeLe (a b : ItvUnion) : ItvUnion × ItvUnion :=
  let p := a.hull.assumeLe b.hull
  (norm ⟨p.1, a.gaps⟩, norm ⟨p.2, b.gaps⟩)

/-- `a` without the constant `k`, if `b` is the constant `k`. -/
def without (a b : ItvUnion) : ItvUnion :=
  match b.asConst with
  | some k => norm ⟨a.hull, (k, k) :: a.gaps⟩
  | none => a

def assumeNe (a b : ItvUnion) : ItvUnion × ItvUnion := (without a b, without b a)

/-! ## Printing -/

/-- The intervals of the hull `[lo, hi]` between the gaps `gs`, sorted by their start. -/
def pieces (lo hi : Bound) : List (Int × Int) → List Itv
  | [] => if lo ≤ hi then [.range lo hi] else []
  | g :: gs =>
    let before := if lo ≤ fin (g.1 - 1) then [.range lo (min hi (fin (g.1 - 1)))] else []
    before ++ pieces (max lo (fin (g.2 + 1))) hi gs

instance : ToString ItvUnion where
  toString u := match u.hull with
    | .bot => "⊥"
    | .range lo hi =>
      let gs := u.gaps.mergeSort fun g h => g.1 ≤ h.1
      match pieces lo hi gs with
      | [] => "⊥"
      | is => " ∪ ".intercalate (is.map toString)

/-! ## Soundness -/

theorem not_inGap {n : Int} {g : Int × Int} : inGap n g = false ↔ n < g.1 ∨ g.2 < n := by
  simp only [inGap, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem mem_gapItv {n : Int} {g : Int × Int} (h : inGap n g = true) : (gapItv g).mem n := by
  simp only [inGap, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [gapItv, Itv.mem, Bound.fin_le_fin]
  exact h

/-- An integer of `u` is in no gap that is `outside u`. -/
theorem outside_sound {u : ItvUnion} {g : Int × Int} {n : Int} (ho : outside u g = true)
    (hn : u.mem n) : inGap n g = false := by
  cases hg : inGap n g
  case false => rfl
  case true =>
    exfalso
    simp only [outside, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at ho
    cases ho
    case inl hbot =>
      have hm := Itv.mem_meet (mem_gapItv hg) hn.1
      rw [hbot] at hm
      exact Itv.mem_bot n hm
    case inr hin =>
      obtain ⟨h, hh, hlo, hhi⟩ := hin
      have hout := not_inGap.mp (hn.2 h hh)
      simp only [inGap, Bool.and_eq_true, decide_eq_true_eq] at hg
      omega

theorem mem_trimLo {gs : List (Int × Int)} {i : Itv} {n : Int} (hi : i.mem n)
    (hg : ∀ g ∈ gs, inGap n g = false) : (trimLo gs i).mem n := by
  unfold trimLo
  split
  next lo _ =>
    split
    next g hf =>
      have hlo := List.find?_some hf
      have hout := not_inGap.mp (hg g (List.mem_of_find?_eq_some hf))
      simp only [inGap, Bool.and_eq_true, decide_eq_true_eq] at hlo
      have hn : lo ≤ n := by
        simp only [Itv.mem, Bound.fin_le_fin] at hi
        exact hi.1
      apply Itv.mem_meet hi
      simp only [Itv.mem, Bound.fin_le_fin, Bound.le_posInf, and_true]
      omega
    next => exact hi
  next => exact hi

theorem mem_trimHi {gs : List (Int × Int)} {i : Itv} {n : Int} (hi : i.mem n)
    (hg : ∀ g ∈ gs, inGap n g = false) : (trimHi gs i).mem n := by
  unfold trimHi
  split
  next hi' =>
    split
    next g hf =>
      have hhi := List.find?_some hf
      have hout := not_inGap.mp (hg g (List.mem_of_find?_eq_some hf))
      simp only [inGap, Bool.and_eq_true, decide_eq_true_eq] at hhi
      have hn : n ≤ hi' := by
        simp only [Itv.mem, Bound.fin_le_fin] at hi
        exact hi.2
      apply Itv.mem_meet hi
      simp only [Itv.mem, Bound.fin_le_fin, Bound.negInf_le, true_and]
      omega
    next => exact hi
  next => exact hi

theorem mem_trim {gs : List (Int × Int)} {i : Itv} {n : Int} (hi : i.mem n)
    (hg : ∀ g ∈ gs, inGap n g = false) (k : Nat) :
    (Nat.repeat (fun j => trimHi gs (trimLo gs j)) k i).mem n := by
  induction k with
  | zero => exact hi
  | succ k ih => exact mem_trimHi (mem_trimLo ih hg) hg

theorem mem_norm {u : ItvUnion} {n : Int} (h : u.mem n) : u.norm.mem n := by
  refine ⟨mem_trim h.1 h.2 _, ?_⟩
  intro g hg
  exact h.2 g (List.mem_filter.mp hg).1

theorem mem_ofItv {i : Itv} {n : Int} (h : i.mem n) : (ofItv i).mem n := by
  refine ⟨h, ?_⟩
  intro g hg
  cases hg

theorem mem_top (n : Int) : top.mem n := mem_ofItv (Itv.mem_top n)

theorem mem_bot (n : Int) : ¬ bot.mem n := fun h => Itv.mem_bot n h.1

theorem mem_const (n : Int) : (const n).mem n := mem_ofItv (Itv.mem_singleton n)

theorem asConst_sound {a : ItvUnion} {n m : Int} (h : a.asConst = some n) (hm : a.mem m) :
    m = n := Itv.asConst_sound h hm.1

/-- `n + k` is in no gap of `gs` moved by `k` if `n` is in no gap of `gs`. -/
theorem outside_shift {gs : List (Int × Int)} {n k : Int} (h : ∀ g ∈ gs, inGap n g = false) :
    ∀ g ∈ gs.map (shift k), inGap (n + k) g = false := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
  rw [← h g' hg']
  simp only [inGap, shift]
  congr 1 <;> exact decide_eq_decide.mpr (by omega)

/-- `k - n` is in no gap of `gs` flipped by `k` if `n` is in no gap of `gs`. -/
theorem outside_flip {gs : List (Int × Int)} {n k : Int} (h : ∀ g ∈ gs, inGap n g = false) :
    ∀ g ∈ gs.map (flip k), inGap (k - n) g = false := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
  rw [← h g' hg']
  simp only [inGap, flip]
  rw [Bool.and_comm]
  congr 1 <;> exact decide_eq_decide.mpr (by omega)

/-- `add` keeps the sums. -/
theorem mem_add {a b : ItvUnion} {n m : Int} (ha : a.mem n) (hb : b.mem m) :
    (add a b).mem (n + m) := by
  unfold add
  split
  · rename_i k hk
    obtain rfl := asConst_sound hk ha
    refine ⟨Itv.mem_add ha.1 hb.1, ?_⟩
    rw [Int.add_comm]
    exact outside_shift hb.2
  · rename_i k _ hk
    obtain rfl := asConst_sound hk hb
    exact ⟨Itv.mem_add ha.1 hb.1, outside_shift ha.2⟩
  · exact mem_ofItv (Itv.mem_add ha.1 hb.1)

/-- `sub` keeps the differences. -/
theorem mem_sub {a b : ItvUnion} {n m : Int} (ha : a.mem n) (hb : b.mem m) :
    (sub a b).mem (n - m) := by
  unfold sub
  split
  · rename_i k hk
    obtain rfl := asConst_sound hk ha
    exact ⟨Itv.mem_sub ha.1 hb.1, outside_flip hb.2⟩
  · rename_i k _ hk
    obtain rfl := asConst_sound hk hb
    refine ⟨Itv.mem_sub ha.1 hb.1, ?_⟩
    rw [Int.sub_eq_add_neg]
    exact outside_shift ha.2
  · exact mem_ofItv (Itv.mem_sub ha.1 hb.1)

theorem mem_leq {a b : ItvUnion} {n : Int} (h : a.mem n) (hl : a.leq b = true) : b.mem n := by
  simp only [leq, Bool.and_eq_true, List.all_eq_true] at hl
  refine ⟨Itv.mem_leq h.1 hl.1, ?_⟩
  intro g hg
  exact outside_sound (hl.2 g hg) h

/-- An integer of `a` or of `b` is in no gap between them. -/
theorem between_sound {a b : Itv} {n : Int} (h : a.mem n ∨ b.mem n) :
    ∀ g ∈ between a b, inGap n g = false := by
  intro g hg
  unfold between at hg
  split at hg
  next hi lo =>
    split at hg
    next =>
      simp only [List.mem_singleton] at hg
      subst hg
      apply not_inGap.mpr
      cases h
      case inl ha =>
        simp only [Itv.mem, Bound.fin_le_fin] at ha
        omega
      case inr hb =>
        simp only [Itv.mem, Bound.fin_le_fin] at hb
        omega
    next => cases hg
  next => cases hg

theorem between_both {a b : Itv} {n : Int} (h : a.mem n ∨ b.mem n) :
    ∀ g ∈ between a b ++ between b a, inGap n g = false := by
  intro g hg
  cases List.mem_append.mp hg
  case inl hg => exact between_sound h g hg
  case inr hg => exact between_sound h.symm g hg

theorem mem_join_l {a b : ItvUnion} {n : Int} (h : a.mem n) : (a.join b).mem n := by
  refine ⟨Itv.mem_join_l h.1, ?_⟩
  intro g hg
  cases List.mem_append.mp hg
  -- the gaps between the hulls
  case inr hb => exact between_both (Or.inl h.1) g hb
  -- the gaps of `a` and `b`
  case inl hg =>
    cases List.mem_append.mp hg
    case inl ha => exact h.2 g (List.mem_filter.mp ha).1
    case inr hb =>
      have ho := (List.mem_filter.mp hb).2
      simp only [Bool.and_eq_true] at ho
      exact outside_sound ho.1 h

theorem mem_join_r {a b : ItvUnion} {n : Int} (h : b.mem n) : (a.join b).mem n := by
  refine ⟨Itv.mem_join_r h.1, ?_⟩
  intro g hg
  cases List.mem_append.mp hg
  -- the gaps between the hulls
  case inr hb => exact between_both (Or.inr h.1) g hb
  -- the gaps of `a` and `b`
  case inl hg =>
    cases List.mem_append.mp hg
    case inl ha => exact outside_sound (List.mem_filter.mp ha).2 h
    case inr hb => exact h.2 g (List.mem_filter.mp hb).1

theorem mem_meet {a b : ItvUnion} {n : Int} (ha : a.mem n) (hb : b.mem n) : (a.meet b).mem n := by
  apply mem_norm
  refine ⟨Itv.mem_meet ha.1 hb.1, ?_⟩
  intro g hg
  cases List.mem_append.mp hg
  case inl hg => exact ha.2 g hg
  case inr hg => exact hb.2 g hg

theorem mem_widen_l {a b : ItvUnion} {n : Int} (h : a.mem n) : (a.widen b).mem n := by
  refine ⟨Itv.mem_widen_l h.1, ?_⟩
  intro g hg
  exact h.2 g (List.mem_filter.mp hg).1
theorem mem_div {a b : ItvUnion} {n m : Int} (ha : a.mem n) (hb : b.mem m) (hm : m ≠ 0) :
    (a.div b).mem (n.tdiv m) := by
  apply mem_ofItv
  cases Int.lt_or_gt_of_ne hm
  case inl hlt =>
    -- `m < 0`: `m` is in the negative part of `b`
    have hneg : (Itv.range negInf (fin (-1))).mem m := by
      simp only [Itv.mem, Bound.negInf_le, Bound.fin_le_fin, true_and]
      omega
    exact Itv.mem_join_l (Itv.mem_div ha.1 (Itv.mem_meet hb.1 hneg) hm)
  case inr hgt =>
    -- `m > 0`: `m` is in the positive part of `b`
    have hpos : (Itv.range (fin 1) posInf).mem m := by
      simp only [Itv.mem, Bound.le_posInf, Bound.fin_le_fin, and_true]
      omega
    exact Itv.mem_join_r (Itv.mem_div ha.1 (Itv.mem_meet hb.1 hpos) hm)


theorem mem_widen_r {a b : ItvUnion} {n : Int} (h : b.mem n) : (a.widen b).mem n := by
  refine ⟨Itv.mem_widen_r h.1, ?_⟩
  intro g hg
  exact outside_sound (List.mem_filter.mp hg).2 h

/-- A constant `k` is in no gap of an `ItvUnion` that has `k`. -/
theorem gaps_any_false {a : ItvUnion} {k : Int} (h : a.mem k) : a.gaps.any (inGap k) = false := by
  simp only [List.any_eq_false]
  intro g hg
  simp [h.2 g hg]

theorem not_apart {a b : ItvUnion} {n : Int} (ha : a.mem n) (hb : b.mem n) : apart a b = false := by
  simp only [apart, Bool.or_eq_false_iff]
  constructor
  · cases hk : b.asConst
    case none => rfl
    case some k =>
      have hnk := asConst_sound hk hb
      subst hnk
      simp [gaps_any_false ha]
  · cases hk : a.asConst
    case none => rfl
    case some k =>
      have hnk := asConst_sound hk ha
      subst hnk
      simp [gaps_any_false hb]

theorem cmpEq_sound {a b : ItvUnion} {n m : Int} (ha : a.mem n) (hb : b.mem m) :
    (n = m → (cmpEq a b).1 = true) ∧ (¬ n = m → (cmpEq a b).2 = true) := by
  have hi := Itv.cmpEq_sound ha.1 hb.1
  constructor
  · intro h
    subst h
    simp only [cmpEq, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨hi.1 rfl, not_apart ha hb⟩
  · exact hi.2

theorem mem_assumeLt {a b : ItvUnion} {n m : Int} (ha : a.mem n) (hb : b.mem m) (h : n < m) :
    (assumeLt a b).1.mem n ∧ (assumeLt a b).2.mem m := by
  have hp := Itv.mem_assumeLt ha.1 hb.1 h
  exact ⟨mem_norm ⟨hp.1, ha.2⟩, mem_norm ⟨hp.2, hb.2⟩⟩

theorem mem_assumeLe {a b : ItvUnion} {n m : Int} (ha : a.mem n) (hb : b.mem m) (h : n ≤ m) :
    (assumeLe a b).1.mem n ∧ (assumeLe a b).2.mem m := by
  have hp := Itv.mem_assumeLe ha.1 hb.1 h
  exact ⟨mem_norm ⟨hp.1, ha.2⟩, mem_norm ⟨hp.2, hb.2⟩⟩

theorem mem_without {a b : ItvUnion} {n m : Int} (ha : a.mem n) (hb : b.mem m) (h : n ≠ m) :
    (without a b).mem n := by
  unfold without
  split
  next k hk =>
    have hmk := asConst_sound hk hb
    subst hmk
    apply mem_norm
    refine ⟨ha.1, ?_⟩
    intro g hg
    cases List.mem_cons.mp hg
    case inl heq =>
      subst heq
      exact not_inGap.mpr (by omega)
    case inr hg => exact ha.2 g hg
  next => exact ha

theorem mem_assumeNe {a b : ItvUnion} {n m : Int} (ha : a.mem n) (hb : b.mem m) (h : n ≠ m) :
    (assumeNe a b).1.mem n ∧ (assumeNe a b).2.mem m :=
  ⟨mem_without ha hb h, mem_without hb ha (Ne.symm h)⟩

end ItvUnion

instance : NumDomain ItvUnion where
  γ := ItvUnion.mem
  top := ItvUnion.top
  bot := ItvUnion.bot
  leq := ItvUnion.leq
  join := ItvUnion.join
  meet := ItvUnion.meet
  widen := ItvUnion.widen
  widenWith := ItvUnion.widenWith
  narrow := ItvUnion.narrow
  const := ItvUnion.const
  asConst := ItvUnion.asConst
  add := ItvUnion.add
  sub := ItvUnion.sub
  mul := ItvUnion.mul
  div := ItvUnion.div
  mod := ItvUnion.mod
  band := ItvUnion.bitOp Itv.band
  bor := ItvUnion.bitOp Itv.bor
  bxor := ItvUnion.bitOp Itv.bxor
  shl := ItvUnion.bitOp Itv.shl
  shr := ItvUnion.bitOp Itv.shr
  cmpLt := ItvUnion.cmpLt
  cmpLe := ItvUnion.cmpLe
  cmpEq := ItvUnion.cmpEq
  assumeLt := ItvUnion.assumeLt
  assumeLe := ItvUnion.assumeLe
  assumeNe := ItvUnion.assumeNe
  top_sound := ItvUnion.mem_top
  bot_sound := ItvUnion.mem_bot
  leq_sound := ItvUnion.mem_leq
  join_sound_l := ItvUnion.mem_join_l
  join_sound_r := ItvUnion.mem_join_r
  meet_sound := ItvUnion.mem_meet
  widen_sound_l := ItvUnion.mem_widen_l
  widen_sound_r := ItvUnion.mem_widen_r
  const_sound := ItvUnion.mem_const
  asConst_sound := ItvUnion.asConst_sound
  add_sound := ItvUnion.mem_add
  sub_sound := ItvUnion.mem_sub
  mul_sound := fun h1 h2 => ItvUnion.mem_ofItv (Itv.mem_mul h1.1 h2.1)
  div_sound := ItvUnion.mem_div
  mod_sound := fun h1 h2 hm => ItvUnion.mem_ofItv (Itv.mem_mod h1.1 h2.1 hm)
  band_sound := fun h1 h2 => ItvUnion.mem_ofItv (Itv.mem_band h1.1 h2.1)
  bor_sound := fun h1 h2 => ItvUnion.mem_ofItv (Itv.mem_bor h1.1 h2.1)
  bxor_sound := fun h1 h2 => ItvUnion.mem_ofItv (Itv.mem_bxor h1.1 h2.1)
  shl_sound := fun h1 h2 hm => ItvUnion.mem_ofItv (Itv.mem_shl h1.1 h2.1 hm)
  shr_sound := fun h1 h2 hm => ItvUnion.mem_ofItv (Itv.mem_shr h1.1 h2.1 hm)
  cmpLt_sound := fun h1 h2 => Itv.cmpLt_sound h1.1 h2.1
  cmpLe_sound := fun h1 h2 => Itv.cmpLe_sound h1.1 h2.1
  cmpEq_sound := ItvUnion.cmpEq_sound
  assumeLt_sound := ItvUnion.mem_assumeLt
  assumeLe_sound := ItvUnion.mem_assumeLe
  assumeNe_sound := ItvUnion.mem_assumeNe

end Diva.AbsInt
