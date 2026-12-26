import Diva.AbsInt.Domain
import Diva.AbsInt.Itv

/-! # Soundness of the interval operations (proved)

Each operation over-approximates its concrete counterpart: for example `mem_add`,
`n ∈ i → m ∈ j → n + m ∈ i.add j`. At the end, intervals as a `NumDomain`. -/

namespace Diva.AbsInt

/-! ## Bounds -/

namespace Bound

@[simp] theorem fin_le_fin {a b : Int} : fin a ≤ fin b ↔ a ≤ b := by
  simp [LE.le, le]
@[simp] theorem negInf_le (a : Bound) : negInf ≤ a := by simp [LE.le, le]
@[simp] theorem le_posInf (a : Bound) : a ≤ posInf := by cases a <;> simp [LE.le, le]
@[simp] theorem not_posInf_le_fin (n : Int) : ¬ posInf ≤ fin n := by simp [LE.le, le]
@[simp] theorem not_fin_le_negInf (n : Int) : ¬ fin n ≤ negInf := by simp [LE.le, le]
@[simp] theorem not_posInf_le_negInf : ¬ posInf ≤ negInf := by simp [LE.le, le]

theorem le_trans {a b c : Bound} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  cases a <;> cases b <;> cases c <;> simp_all; omega

theorem le_total (a b : Bound) : a ≤ b ∨ b ≤ a := by
  cases a <;> cases b <;> simp; omega

theorem min_le {a b n : Bound} (h : a ≤ n) : min a b ≤ n := by
  simp only [min]
  split
  · exact h
  · rename_i hab; exact le_trans ((le_total a b).resolve_left hab) h

theorem min_le' {a b n : Bound} (h : b ≤ n) : min a b ≤ n := by
  simp only [min]
  split
  · rename_i hab; exact le_trans hab h
  · exact h

theorem le_max {a b n : Bound} (h : n ≤ a) : n ≤ max a b := by
  simp only [max]
  split
  · rename_i hab; exact le_trans h hab
  · exact h

theorem le_max' {a b n : Bound} (h : n ≤ b) : n ≤ max a b := by
  simp only [max]
  split
  · exact h
  · rename_i hab; exact le_trans h ((le_total a b).resolve_left hab)

theorem max_le {a b n : Bound} (h1 : a ≤ n) (h2 : b ≤ n) : max a b ≤ n := by
  simp only [max]
  split <;> assumption

theorem le_min {a b n : Bound} (h1 : n ≤ a) (h2 : n ≤ b) : n ≤ min a b := by
  simp only [min]
  split <;> assumption

/-- Adding lower bounds. -/
theorem add_le {a c : Bound} {n m : Int} (h1 : a ≤ fin n) (h2 : c ≤ fin m) :
    a + c ≤ fin (n + m) := by
  show Bound.add a c ≤ _
  cases a <;> cases c <;> simp_all [Bound.add] <;> omega

/-- Adding upper bounds. -/
theorem le_add {b d : Bound} {n m : Int} (h1 : fin n ≤ b) (h2 : fin m ≤ d) :
    fin (n + m) ≤ b + d := by
  show _ ≤ Bound.add b d
  cases b <;> cases d <;> simp_all [Bound.add] <;> omega

theorem neg_le {d : Bound} {m : Int} (h : fin m ≤ d) : -d ≤ fin (-m) := by
  show Bound.neg d ≤ _
  cases d <;> simp_all [Bound.neg] <;> omega

theorem le_neg {a : Bound} {m : Int} (h : a ≤ fin m) : fin (-m) ≤ -a := by
  show _ ≤ Bound.neg a
  cases a <;> simp_all [Bound.neg] <;> omega

/-- Below an upper bound `d` of a larger integer: `n < m ≤ d → n ≤ d - 1`. -/
theorem le_sub_one {d : Bound} {n m : Int} (hm : fin m ≤ d) (h : n < m) :
    fin n ≤ d + fin (-1) := by
  show _ ≤ Bound.add d _
  cases d <;> simp_all [Bound.add] <;> omega

/-- Above a lower bound `a` of a smaller integer: `a ≤ n < m → a + 1 ≤ m`. -/
theorem add_one_le {a : Bound} {n m : Int} (hn : a ≤ fin n) (h : n < m) :
    a + fin 1 ≤ fin m := by
  show Bound.add a _ ≤ _
  cases a <;> simp_all [Bound.add] <;> omega

/-- `x.tdiv k` for `k < 0`, via a positive divisor. -/
private theorem tdiv_of_neg (x k : Int) : x.tdiv k = -(x.tdiv (-k)) := by
  rw [Int.tdiv_neg, Int.neg_neg]

/-- Dividing a lower bound by `k > 0`. -/
theorem divBy_le_pos {a : Bound} {n k : Int} (hk : 0 < k) (h : a ≤ fin n) :
    a.divBy k ≤ fin (n.tdiv k) := by
  cases a <;> simp_all [divBy]
  exact Int.tdiv_le_tdiv hk h

/-- Dividing an upper bound by `k > 0`. -/
theorem le_divBy_pos {b : Bound} {n k : Int} (hk : 0 < k) (h : fin n ≤ b) :
    fin (n.tdiv k) ≤ b.divBy k := by
  cases b <;> simp_all [divBy]
  exact Int.tdiv_le_tdiv hk h

/-- Dividing an upper bound by `k < 0` gives a lower bound. -/
theorem divBy_le_neg {b : Bound} {n k : Int} (hk : k < 0) (h : fin n ≤ b) :
    b.divBy k ≤ fin (n.tdiv k) := by
  cases b <;> simp_all [divBy, Int.not_lt.mpr (Int.le_of_lt hk)]
  rename_i y
  have := Int.tdiv_le_tdiv (c := -k) (by omega) h
  rw [tdiv_of_neg y, tdiv_of_neg n]; omega

/-- Dividing a lower bound by `k < 0` gives an upper bound. -/
theorem le_divBy_neg {a : Bound} {n k : Int} (hk : k < 0) (h : a ≤ fin n) :
    fin (n.tdiv k) ≤ a.divBy k := by
  cases a <;> simp_all [divBy, Int.not_lt.mpr (Int.le_of_lt hk)]
  rename_i x
  have := Int.tdiv_le_tdiv (c := -k) (by omega) h
  rw [tdiv_of_neg x, tdiv_of_neg n]; omega

end Bound

/-! ## Intervals -/

namespace Itv

open Bound

theorem lin {a b n : Int} (h1 : a ≤ n) (h2 : n ≤ b) (m : Int) :
    min (a * m) (b * m) ≤ n * m ∧ n * m ≤ max (a * m) (b * m) := by
  rcases Int.le_total 0 m with hm | hm
  · have := Int.mul_le_mul_of_nonneg_right h1 hm
    have := Int.mul_le_mul_of_nonneg_right h2 hm; omega
  · have := Int.mul_le_mul_of_nonpos_right h1 hm
    have := Int.mul_le_mul_of_nonpos_right h2 hm; omega

theorem corners {a b c d n m : Int} (h1 : a ≤ n) (h2 : n ≤ b) (h3 : c ≤ m) (h4 : m ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ n * m ∧
    n * m ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have l1 := lin h1 h2 m
  have la := lin h3 h4 a
  have lb := lin h3 h4 b
  rw [Int.mul_comm c a, Int.mul_comm d a, Int.mul_comm m a] at la
  rw [Int.mul_comm c b, Int.mul_comm d b, Int.mul_comm m b] at lb
  omega

theorem mem_singleton (n : Int) : (singleton n).mem n := by simp [mem, singleton]

/-- A singleton interval contains only its one integer. -/
theorem asConst_sound {a : Itv} {n m : Int} (h : a.asConst = some n) (hm : a.mem m) :
    m = n := by
  match a, h with
  | range (fin lo) (fin hi), h =>
    simp only [asConst] at h
    split at h
    case isTrue heq =>
      cases h
      simp only [mem, fin_le_fin] at hm
      omega
    case isFalse => cases h

theorem mem_top (n : Int) : top.mem n := by simp [mem, top]

theorem mem_bot (n : Int) : ¬ bot.mem n := by simp [mem]

theorem mem_leq {i j : Itv} {n : Int} (h : i.mem n) (hl : i.leq j = true) : j.mem n := by
  cases i <;> cases j <;> simp_all [mem, leq]
  exact ⟨le_trans hl.1 h.1, le_trans h.2 hl.2⟩

theorem mem_join_l {i j : Itv} {n : Int} (h : i.mem n) : (i.join j).mem n := by
  cases i <;> cases j <;> simp_all [mem, join]
  exact ⟨min_le h.1, le_max h.2⟩

theorem mem_join_r {i j : Itv} {n : Int} (h : j.mem n) : (i.join j).mem n := by
  cases i <;> cases j <;> simp_all [mem, join]
  exact ⟨min_le' h.1, le_max' h.2⟩

theorem mem_meet {i j : Itv} {n : Int} (h1 : i.mem n) (h2 : j.mem n) : (i.meet j).mem n := by
  cases i <;> cases j <;> simp_all [mem]
  rename_i a b c d
  have lo := max_le h1.1 h2.1
  have hi := le_min h1.2 h2.2
  simp only [meet, ite_eq_left (le_trans lo hi)]
  exact ⟨lo, hi⟩

theorem mem_widen_l {i j : Itv} {n : Int} (h : i.mem n) : (i.widen j).mem n := by
  cases i <;> cases j <;> simp_all [mem, widen]
  constructor
  · split <;> simp_all
  · split <;> simp_all

theorem mem_widen_r {i j : Itv} {n : Int} (h : j.mem n) : (i.widen j).mem n := by
  cases i <;> cases j <;> simp_all [mem, widen]
  constructor
  · split
    · rename_i hac; exact le_trans hac h.1
    · simp
  · split
    · rename_i hdb; exact le_trans h.2 hdb
    · simp

theorem mem_add {i j : Itv} {n m : Int} (h1 : i.mem n) (h2 : j.mem m) :
    (i.add j).mem (n + m) := by
  cases i <;> cases j <;> simp_all [mem, add]
  exact ⟨add_le h1.1 h2.1, le_add h1.2 h2.2⟩

theorem mem_sub {i j : Itv} {n m : Int} (h1 : i.mem n) (h2 : j.mem m) :
    (i.sub j).mem (n - m) := by
  cases i <;> cases j <;> simp_all [mem, sub]
  rw [Int.sub_eq_add_neg]
  exact ⟨add_le h1.1 (neg_le h2.2), le_add h1.2 (le_neg h2.1)⟩

theorem mem_mul {i j : Itv} {n m : Int} (h1 : i.mem n) (h2 : j.mem m) :
    (i.mul j).mem (n * m) := by
  unfold mul
  split
  · simp [mem] at h1
  · simp [mem] at h2
  · simp only [mem, fin_le_fin] at *
    exact corners h1.1 h1.2 h2.1 h2.2
  next a _ c _ _ =>
    split
    next hpos =>
      -- both lower bounds are `≥ 0`: the product is in `[a * c, +∞]`
      obtain ⟨ha, hc⟩ := hpos
      simp only [mem, fin_le_fin] at h1 h2 ⊢
      constructor
      · exact Int.mul_le_mul h1.1 h2.1 hc (by omega)
      · exact le_posInf _
    next => exact mem_top _
  · exact mem_top _

/-- For `0 ≤ n` and `0 < k ≤ m`: `0 ≤ n / m ≤ n / k`. -/
private theorem tdiv_le_of_le {n k m : Int} (hn : 0 ≤ n) (hk : 0 < k) (hkm : k ≤ m) :
    0 ≤ n.tdiv m ∧ n.tdiv m ≤ n.tdiv k := by
  rw [Int.tdiv_eq_ediv_of_nonneg hn, Int.tdiv_eq_ediv_of_nonneg hn]
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt hk)
  obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
  constructor
  · exact Int.ediv_nonneg hn (by omega)
  · rw [Int.ofNat_ediv_ofNat, Int.ofNat_ediv_ofNat]
    exact Int.ofNat_le.mpr (Nat.div_le_div_left (by omega) (by omega))

/-- For `0 < k ≤ m`: `n / m` is between `0` and `n / k`. -/
private theorem tdiv_between_pos {n k m : Int} (hk : 0 < k) (hkm : k ≤ m) :
    (0 ≤ n → 0 ≤ n.tdiv m ∧ n.tdiv m ≤ n.tdiv k) ∧
      (n ≤ 0 → n.tdiv k ≤ n.tdiv m ∧ n.tdiv m ≤ 0) := by
  constructor
  · intro hn
    exact tdiv_le_of_le hn hk hkm
  · intro hn
    -- `n = -p` with `0 ≤ p`, and `(-p) / m = -(p / m)`
    have h := tdiv_le_of_le (n := -n) (by omega) hk hkm
    rw [Int.neg_tdiv, Int.neg_tdiv] at h
    omega

/-- For `m ≤ k < 0`: `n / m` is between `0` and `n / k`. -/
private theorem tdiv_between_neg {n k m : Int} (hk : k < 0) (hmk : m ≤ k) :
    (0 ≤ n → n.tdiv k ≤ n.tdiv m ∧ n.tdiv m ≤ 0) ∧
      (n ≤ 0 → 0 ≤ n.tdiv m ∧ n.tdiv m ≤ n.tdiv k) := by
  -- `n / m = -(n / (-m))`, with `0 < -k ≤ -m`
  have h := tdiv_between_pos (n := n) (k := -k) (m := -m) (by omega) (by omega)
  rw [Int.tdiv_neg, Int.tdiv_neg] at h
  constructor
  · intro hn
    have := h.1 hn
    omega
  · intro hn
    have := h.2 hn
    omega

theorem mem_divPos {a b : Bound} {n k m : Int} (h1 : (range a b).mem n) (hk : 0 < k)
    (hkm : k ≤ m) : (divPos a b k).mem (n.tdiv m) := by
  simp only [mem, divPos] at h1 ⊢
  have h := tdiv_between_pos (n := n) hk hkm
  by_cases hn : 0 ≤ n
  · have hq := h.1 hn
    constructor
    · exact min_le' (fin_le_fin.mpr hq.1)
    · exact le_max (le_trans (fin_le_fin.mpr hq.2) (le_divBy_pos hk h1.2))
  · have hq := h.2 (by omega)
    constructor
    · exact min_le (le_trans (divBy_le_pos hk h1.1) (fin_le_fin.mpr hq.1))
    · exact le_max' (fin_le_fin.mpr hq.2)

theorem mem_divNeg {a b : Bound} {n k m : Int} (h1 : (range a b).mem n) (hk : k < 0)
    (hmk : m ≤ k) : (divNeg a b k).mem (n.tdiv m) := by
  simp only [mem, divNeg] at h1 ⊢
  have h := tdiv_between_neg (n := n) hk hmk
  by_cases hn : 0 ≤ n
  · have hq := h.1 hn
    constructor
    · exact min_le (le_trans (divBy_le_neg hk h1.2) (fin_le_fin.mpr hq.1))
    · exact le_max' (fin_le_fin.mpr hq.2)
  · have hq := h.2 (by omega)
    constructor
    · exact min_le' (fin_le_fin.mpr hq.1)
    · exact le_max (le_trans (fin_le_fin.mpr hq.2) (le_divBy_neg hk h1.1))

/-- Truncating division by a constant is monotone (`k > 0`) or antitone (`k < 0`). By a
    divisor of one sign, see `mem_divPos` and `mem_divNeg`. By `0` only, there is no `m`. -/
theorem mem_div {i j : Itv} {n m : Int} (h1 : i.mem n) (h2 : j.mem m) (hm : m ≠ 0) :
    (i.div j).mem (n.tdiv m) := by
  unfold div
  split
  · simp [mem] at h1
  · simp [mem] at h2
  next a b k k' =>
    simp only [mem, fin_le_fin] at h2
    split
    next hk =>
      obtain ⟨hkk, hpos⟩ := hk
      obtain rfl : m = k := by omega
      simp only [mem] at h1
      exact ⟨divBy_le_pos hpos h1.1, le_divBy_pos hpos h1.2⟩
    next =>
      split
      next hk =>
        obtain ⟨hkk, hneg⟩ := hk
        obtain rfl : m = k := by omega
        simp only [mem] at h1
        exact ⟨divBy_le_neg hneg h1.2, le_divBy_neg hneg h1.1⟩
      next =>
        split
        next hz => omega
        next =>
          split
          next hpos => exact mem_divPos h1 hpos h2.1
          next =>
            split
            next hneg => exact mem_divNeg h1 hneg h2.2
            next => exact mem_top _
  next a b k =>
    simp only [mem, fin_le_fin, le_posInf, and_true] at h2
    split
    next hpos => exact mem_divPos h1 hpos h2
    next => exact mem_top _
  next a b k =>
    simp only [mem, fin_le_fin, negInf_le, true_and] at h2
    split
    next hneg => exact mem_divNeg h1 hneg h2
    next => exact mem_top _
  · exact mem_top _

/-- `|n mod m| ≤ |m| - 1`. -/
private theorem tmod_bound (n : Int) {m : Int} (hm : m ≠ 0) :
    -((m.natAbs : Int) - 1) ≤ n.tmod m ∧ n.tmod m ≤ (m.natAbs : Int) - 1 := by
  have habs := Int.natAbs_tmod n m  -- `|n mod m| = |n| % |m|`
  have hlt := Nat.mod_lt n.natAbs (Int.natAbs_pos.mpr hm)
  omega

/-- For `n ≥ 0`: `0 ≤ n mod m ≤ n`. -/
private theorem tmod_nonneg_le {n : Int} (m : Int) (hn : 0 ≤ n) :
    0 ≤ n.tmod m ∧ n.tmod m ≤ n := by
  have habs := Int.natAbs_tmod n m  -- `|n mod m| = |n| % |m|`
  have hle := Nat.mod_le n.natAbs m.natAbs
  have h0 := Int.tmod_nonneg m hn
  omega

/-- If `a ≤ n ≤ b`, and `a` and `b` have the same quotient by `c`, then so does `n`,
    and `a % c ≤ n % c ≤ b % c`. -/
private theorem emod_between {a n b c : Int} (hc : 0 < c) (h1 : a ≤ n) (h2 : n ≤ b)
    (hab : a / c = b / c) : a % c ≤ n % c ∧ n % c ≤ b % c := by
  have q1 : a / c ≤ n / c := Int.ediv_le_ediv hc h1
  have q2 : n / c ≤ b / c := Int.ediv_le_ediv hc h2
  have hq : n / c = a / c := by omega
  have ea := Int.emod_def a c
  have en := Int.emod_def n c
  have eb := Int.emod_def b c
  rw [hq] at en
  rw [← hab] at eb
  generalize c * (a / c) = t at ea en eb
  omega

/-- For `0 ≤ n`, the truncating `n mod k` is `n % |k|`. -/
private theorem tmod_eq_emod_natAbs {n : Int} (k : Int) (h : 0 ≤ n) :
    n.tmod k = n % (k.natAbs : Int) := by
  rw [Int.tmod_eq_emod_of_nonneg h]
  rcases Int.natAbs_eq k with hk | hk
  case inl => rw [← hk]
  case inr =>
    rw [hk, Int.emod_neg]
    simp

/-- `modExact?` is sound: if it gives `i`, then `n mod k` is in `i` for `n` in `[a, b]`. -/
theorem mem_modExact {a b : Bound} {i : Itv} {n k : Int} (hk : k ≠ 0)
    (h : modExact? k.natAbs a b = some i) (h1 : a ≤ fin n ∧ fin n ≤ b) :
    i.mem (n.tmod k) := by
  have hc : (0 : Int) < k.natAbs := by
    have := Int.natAbs_pos.mpr hk
    omega
  unfold modExact? at h
  split at h
  next a b =>
    simp only [fin_le_fin] at h1
    split at h
    next hp =>
      -- `0 ≤ a`: `n mod k` is `n % |k|`
      obtain ⟨ha, hab⟩ := hp
      simp only [Option.some.injEq] at h
      subst h
      rw [tmod_eq_emod_natAbs k (by omega)]
      simp only [mem, fin_le_fin]
      exact emod_between hc h1.1 h1.2 hab
    next =>
      split at h
      next hp =>
        -- `b ≤ 0`: `n mod k` is `-((-n) % |k|)`
        obtain ⟨hb, hab⟩ := hp
        simp only [Option.some.injEq] at h
        subst h
        have e : n.tmod k = -((-n) % (k.natAbs : Int)) := by
          rw [← tmod_eq_emod_natAbs k (by omega), Int.neg_tmod, Int.neg_neg]
        rw [e]
        have hn := emod_between hc (by omega : -b ≤ -n) (by omega : -n ≤ -a) hab
        simp only [mem, fin_le_fin]
        omega
      next => simp at h
  next => simp at h

/-- `|n mod k| < |k|`, and `0 ≤ n mod k ≤ n` when `0 ≤ n`. -/
theorem mem_mod {i j : Itv} {n m : Int} (h1 : i.mem n) (h2 : j.mem m) (hm : m ≠ 0) :
    (i.mod j).mem (n.tmod m) := by
  unfold mod
  split
  · simp [mem] at h1
  · simp [mem] at h2
  next a b k k' =>
    simp only [mem, fin_le_fin] at h1 h2
    split
    next hk =>
      -- the divisor is the constant `k`, so `m = k`
      obtain ⟨hkk, -⟩ := hk
      obtain rfl : m = k := by omega
      split
      next i hi =>
        -- all the values have the same quotient
        exact mem_modExact hm hi h1
      next =>
        -- the values have different quotients
        have hb := tmod_bound n hm
        split
        next ha =>
          -- `n ≥ 0`: the result is in `[0, min (|m| - 1) b]`
          have hn : 0 ≤ n := by simpa using le_trans ha h1.1
          have ⟨h0, hle⟩ := tmod_nonneg_le m hn
          simp only [mem, fin_le_fin]
          exact ⟨h0, le_min (fin_le_fin.mpr hb.2) (le_trans (fin_le_fin.mpr hle) h1.2)⟩
        next =>
          -- otherwise: `[-(|m| - 1), |m| - 1]`
          simp only [mem, fin_le_fin]
          exact hb
    next => exact mem_top _
  · exact mem_top _

theorem mem_assumeLt {i j : Itv} {n m : Int} (h1 : i.mem n) (h2 : j.mem m) (h : n < m) :
    (assumeLt i j).1.mem n ∧ (assumeLt i j).2.mem m := by
  cases i with
  | bot => simp [mem] at h1
  | range a b =>
    cases j with
    | bot => simp [mem] at h2
    | range c d =>
      simp only [mem] at h1 h2
      simp only [assumeLt]
      constructor
      · -- `n ≤ d - 1`, since `n < m ≤ d`
        exact mem_meet h1 ⟨negInf_le _, le_sub_one h2.2 h⟩
      · -- `a + 1 ≤ m`, since `a ≤ n < m`
        exact mem_meet h2 ⟨add_one_le h1.1 h, le_posInf _⟩

theorem mem_assumeLe {i j : Itv} {n m : Int} (h1 : i.mem n) (h2 : j.mem m) (h : n ≤ m) :
    (assumeLe i j).1.mem n ∧ (assumeLe i j).2.mem m := by
  cases i with
  | bot => simp [mem] at h1
  | range a b =>
    cases j with
    | bot => simp [mem] at h2
    | range c d =>
      simp only [mem] at h1 h2
      simp only [assumeLe]
      constructor
      · -- `n ≤ d`, since `n ≤ m ≤ d`
        exact mem_meet h1 ⟨negInf_le _, le_trans (fin_le_fin.mpr h) h2.2⟩
      · -- `a ≤ m`, since `a ≤ n ≤ m`
        exact mem_meet h2 ⟨le_trans h1.1 (fin_le_fin.mpr h), le_posInf _⟩

theorem cmpLt_sound {i j : Itv} {n m : Int} (h1 : i.mem n) (h2 : j.mem m) :
    (n < m → (cmpLt i j).1 = true) ∧ (¬ n < m → (cmpLt i j).2 = true) := by
  cases i with
  | bot => simp [mem] at h1
  | range a b => cases j with
    | bot => simp [mem] at h2
    | range c d =>
      simp only [mem] at h1 h2
      constructor <;> intro h <;> simp only [cmpLt]
      · cases a <;> cases d <;> simp_all; omega
      · cases b <;> cases c <;> simp_all; omega

theorem cmpLe_sound {i j : Itv} {n m : Int} (h1 : i.mem n) (h2 : j.mem m) :
    (n ≤ m → (cmpLe i j).1 = true) ∧ (¬ n ≤ m → (cmpLe i j).2 = true) := by
  cases i with
  | bot => simp [mem] at h1
  | range a b => cases j with
    | bot => simp [mem] at h2
    | range c d =>
      simp only [mem] at h1 h2
      constructor <;> intro h <;> simp only [cmpLe]
      · cases a <;> cases d <;> simp_all; omega
      · cases b <;> cases c <;> simp_all; omega

theorem cmpEq_sound {i j : Itv} {n m : Int} (h1 : i.mem n) (h2 : j.mem m) :
    (n = m → (cmpEq i j).1 = true) ∧ (¬ n = m → (cmpEq i j).2 = true) := by
  cases i with
  | bot => simp [mem] at h1
  | range a b => cases j with
    | bot => simp [mem] at h2
    | range c d =>
      simp only [mem] at h1 h2
      constructor <;> intro h <;> simp only [cmpEq]
      · cases b <;> cases c <;> cases d <;> cases a <;> simp_all <;> omega
      · cases a <;> cases b <;> cases c <;> cases d <;> simp_all <;> omega

/-! ## Bit operations -/

/-- `2^k ≤ 2^l` for `k ≤ l`. -/
private theorem two_pow_le {k l : Nat} (h : k ≤ l) : (2 : Int) ^ k ≤ 2 ^ l := by
  have := Nat.pow_le_pow_right (n := 2) (by decide) h
  exact_mod_cast this

theorem inBits_bitLen (n : Int) : Bits.InBits (bitLen n) n := by
  unfold Bits.InBits bitLen
  by_cases hn : n < 0
  · simp only [hn, ite_true]
    have h := Int.ofNat_lt.mpr (@Nat.lt_log2_self (-n - 1).toNat)
    simp only [Int.natCast_pow, Int.cast_ofNat_Int] at h
    generalize (2 : Int) ^ ((-n - 1).toNat.log2 + 1) = p at h ⊢
    omega
  · simp only [hn, ite_false]
    have h := Int.ofNat_lt.mpr (@Nat.lt_log2_self n.toNat)
    simp only [Int.natCast_pow, Int.cast_ofNat_Int] at h
    generalize (2 : Int) ^ (n.toNat.log2 + 1) = p at h ⊢
    omega

theorem inBits_mono {k l : Nat} {n : Int} (h : Bits.InBits k n) (hkl : k ≤ l) :
    Bits.InBits l n := by
  have := two_pow_le hkl
  unfold Bits.InBits at *
  omega

/-- `bitsRange i j` holds every `r` that fits in `k + 1` bits when `n` and `m` do. -/
theorem mem_bitsRange {i j : Itv} {n m r : Int} (h1 : i.mem n) (h2 : j.mem m)
    (hr : ∀ k, Bits.InBits k n → Bits.InBits k m → Bits.InBits k r) :
    (bitsRange i j).mem r := by
  unfold bitsRange
  split
  next a b c d =>
    simp only [mem, fin_le_fin] at h1 h2 ⊢
    generalize hk : max (max (bitLen a) (bitLen b)) (max (bitLen c) (bitLen d)) = k
    have ha := inBits_mono (inBits_bitLen a) (show bitLen a ≤ k by omega)
    have hb := inBits_mono (inBits_bitLen b) (show bitLen b ≤ k by omega)
    have hc := inBits_mono (inBits_bitLen c) (show bitLen c ≤ k by omega)
    have hd := inBits_mono (inBits_bitLen d) (show bitLen d ≤ k by omega)
    unfold Bits.InBits at ha hb hc hd
    have := hr k (by unfold Bits.InBits; omega) (by unfold Bits.InBits; omega)
    unfold Bits.InBits at this
    omega
  next => exact mem_top _

/-- From `a ≤ n` with `0 ≤ a`: `0 ≤ n`. -/
private theorem nonneg_of {a : Bound} {n : Int} (ha : fin 0 ≤ a) (h : a ≤ fin n) : 0 ≤ n := by
  simpa using le_trans ha h

theorem mem_band {i j : Itv} {n m : Int} (h1 : i.mem n) (h2 : j.mem m) :
    (i.band j).mem (Bits.land n m) := by
  unfold band
  split
  · simp [mem] at h1
  · simp [mem] at h2
  next a b c d =>
    split
    next ha =>
      simp only [mem] at h1 h2 ⊢
      have ⟨h0, hle⟩ := Bits.land_le_left (y := m) (nonneg_of ha h1.1)
      refine ⟨fin_le_fin.mpr h0, ?_⟩
      split
      next hc =>
        have ⟨_, hle'⟩ := Bits.land_le_right (x := n) (nonneg_of hc h2.1)
        exact le_min (le_trans (fin_le_fin.mpr hle) h1.2) (le_trans (fin_le_fin.mpr hle') h2.2)
      next => exact le_trans (fin_le_fin.mpr hle) h1.2
    next =>
      split
      next hc =>
        simp only [mem] at h1 h2 ⊢
        have ⟨h0, hle⟩ := Bits.land_le_right (x := n) (nonneg_of hc h2.1)
        exact ⟨fin_le_fin.mpr h0, le_trans (fin_le_fin.mpr hle) h2.2⟩
      next => exact mem_bitsRange h1 h2 fun _ hx hy => Bits.land_inBits hx hy

theorem mem_bor {i j : Itv} {n m : Int} (h1 : i.mem n) (h2 : j.mem m) :
    (i.bor j).mem (Bits.lor n m) := by
  unfold bor
  split
  · simp [mem] at h1
  · simp [mem] at h2
  next a b c d =>
    have hbits := mem_bitsRange h1 h2 fun _ hx hy => Bits.lor_inBits hx hy
    split
    next hpos =>
      simp only [mem] at h1 h2
      have ⟨hx, hy⟩ := Bits.le_lor (nonneg_of hpos.1 h1.1) (nonneg_of hpos.2 h2.1)
      refine mem_meet ?_ hbits
      simp only [mem]
      exact ⟨max_le (le_trans h1.1 (fin_le_fin.mpr hx)) (le_trans h2.1 (fin_le_fin.mpr hy)),
        le_posInf _⟩
    next => exact hbits

theorem mem_bxor {i j : Itv} {n m : Int} (h1 : i.mem n) (h2 : j.mem m) :
    (i.bxor j).mem (Bits.lxor n m) := by
  unfold bxor
  split
  · simp [mem] at h1
  · simp [mem] at h2
  next a b c d =>
    have hbits := mem_bitsRange h1 h2 fun _ hx hy => Bits.lxor_inBits hx hy
    split
    next hpos =>
      simp only [mem] at h1 h2
      have h0 := Bits.lxor_nonneg (nonneg_of hpos.1 h1.1) (nonneg_of hpos.2 h2.1)
      refine mem_meet ?_ hbits
      simp only [mem, fin_le_fin]
      exact ⟨h0, le_posInf _⟩
    next => exact hbits

theorem mem_amounts {j : Itv} {m : Int} (h : j.mem m) (hm : 0 ≤ m) : (amounts j).mem m :=
  mem_meet h (by simp [mem]; exact hm)

theorem mem_pow2 {j : Itv} {m : Int} (h : j.mem m) : (pow2 j).mem (2 ^ m.toNat) := by
  unfold pow2
  split
  · simp [mem] at h
  next k l =>
    simp only [mem, fin_le_fin] at h ⊢
    exact ⟨two_pow_le (Int.toNat_le_toNat h.1), two_pow_le (Int.toNat_le_toNat h.2)⟩
  next k _ _ =>
    simp only [mem, fin_le_fin] at h ⊢
    exact ⟨two_pow_le (Int.toNat_le_toNat h.1), le_posInf _⟩
  next => exact mem_top _

theorem mem_shl {i j : Itv} {n m : Int} (h1 : i.mem n) (h2 : j.mem m) (hm : 0 ≤ m) :
    (i.shl j).mem (n <<< m.toNat) := by
  rw [Bits.shl_eq]
  exact mem_mul h1 (mem_pow2 (mem_amounts h2 hm))

private theorem shrLo_le {a : Bound} {n : Int} {K M : Nat} {L : Option Nat} (hKM : K ≤ M)
    (hL : ∀ l, L = some l → M ≤ l) (h : a ≤ fin n) : shrLo K L a ≤ fin (n >>> M) := by
  cases a with
  | negInf => simp [shrLo]
  | posInf => simp at h
  | fin x =>
    simp only [fin_le_fin] at h
    simp only [shrLo]
    split
    next hx =>
      have hn : 0 ≤ n := by omega
      cases L with
      | none => simpa using (Bits.shr_anti_nonneg hn (Nat.le_refl M)).1
      | some l =>
        simp only [fin_le_fin]
        exact Int.le_trans (Bits.shr_mono l h) (Bits.shr_anti_nonneg hn (hL l rfl)).2
    next hx =>
      simp only [fin_le_fin]
      have h1 := Bits.shr_mono K h
      by_cases hn : n < 0
      · exact Int.le_trans h1 (Bits.shr_mono_neg hn hKM).1
      · have := (Bits.shr_mono_neg (show x < 0 by omega) (Nat.le_refl K)).2
        have := (Bits.shr_anti_nonneg (show 0 ≤ n by omega) (Nat.le_refl M)).1
        omega

private theorem le_shrHi {b : Bound} {n : Int} {K M : Nat} {L : Option Nat} (hKM : K ≤ M)
    (hL : ∀ l, L = some l → M ≤ l) (h : fin n ≤ b) : fin (n >>> M) ≤ shrHi K L b := by
  cases b with
  | posInf => simp [shrHi]
  | negInf => simp at h
  | fin y =>
    simp only [fin_le_fin] at h
    simp only [shrHi]
    split
    next hy =>
      simp only [fin_le_fin]
      exact Int.le_trans (Bits.shr_mono M h) (Bits.shr_anti_nonneg hy hKM).2
    next hy =>
      have hn : n < 0 := by omega
      cases L with
      | none =>
        have := (Bits.shr_mono_neg hn (Nat.le_refl M)).2
        simp only [fin_le_fin]
        omega
      | some l =>
        simp only [fin_le_fin]
        exact Int.le_trans (Bits.shr_mono_neg hn (hL l rfl)).1 (Bits.shr_mono l h)

theorem mem_shr {i j : Itv} {n m : Int} (h1 : i.mem n) (h2 : j.mem m) (hm : 0 ≤ m) :
    (i.shr j).mem (n >>> m.toNat) := by
  have h2' := mem_amounts h2 hm
  unfold shr
  generalize amounts j = j' at h2' ⊢
  cases i with
  | bot => simp [mem] at h1
  | range a b =>
    cases j' with
    | bot => simp [mem] at h2'
    | range lo hi =>
      cases lo with
      | negInf => exact mem_top _
      | posInf => exact mem_top _
      | fin k =>
        simp only [mem] at h1 h2' ⊢
        have hKM : k.toNat ≤ m.toNat := Int.toNat_le_toNat (by simpa using h2'.1)
        have hL : ∀ l, (match hi with | fin l => some l.toNat | _ => none) = some l →
            m.toNat ≤ l := by
          intro l hl
          cases hi with
          | fin l' =>
            simp only [Option.some.injEq] at hl
            subst hl
            exact Int.toNat_le_toNat (by simpa using h2'.2)
          | negInf => simp at hl
          | posInf => simp at hl
        exact ⟨shrLo_le hKM hL h1.1, le_shrHi hKM hL h1.2⟩

end Itv

/-! ## Intervals as a `NumDomain` -/

instance : NumDomain Itv where
  γ := Itv.mem
  top := Itv.top
  bot := Itv.bot
  leq := Itv.leq
  join := Itv.join
  meet := Itv.meet
  widen := Itv.widen
  widenWith := Itv.widenWith
  narrow := Itv.narrow
  const := Itv.singleton
  asConst := Itv.asConst
  add := Itv.add
  sub := Itv.sub
  mul := Itv.mul
  div := Itv.div
  mod := Itv.mod
  band := Itv.band
  bor := Itv.bor
  bxor := Itv.bxor
  shl := Itv.shl
  shr := Itv.shr
  cmpLt := Itv.cmpLt
  cmpLe := Itv.cmpLe
  cmpEq := Itv.cmpEq
  assumeLt := Itv.assumeLt
  assumeLe := Itv.assumeLe
  -- an interval has no holes: `x ≠ y` narrows nothing
  assumeNe := fun a b => (a, b)
  top_sound := Itv.mem_top
  bot_sound := Itv.mem_bot
  leq_sound := Itv.mem_leq
  join_sound_l := Itv.mem_join_l
  join_sound_r := Itv.mem_join_r
  meet_sound := Itv.mem_meet
  widen_sound_l := Itv.mem_widen_l
  widen_sound_r := Itv.mem_widen_r
  const_sound := Itv.mem_singleton
  asConst_sound := Itv.asConst_sound
  add_sound := Itv.mem_add
  sub_sound := Itv.mem_sub
  mul_sound := Itv.mem_mul
  div_sound := Itv.mem_div
  mod_sound := Itv.mem_mod
  band_sound := Itv.mem_band
  bor_sound := Itv.mem_bor
  bxor_sound := Itv.mem_bxor
  shl_sound := Itv.mem_shl
  shr_sound := Itv.mem_shr
  cmpLt_sound := Itv.cmpLt_sound
  cmpLe_sound := Itv.cmpLe_sound
  cmpEq_sound := Itv.cmpEq_sound
  assumeLt_sound := Itv.mem_assumeLt
  assumeLe_sound := Itv.mem_assumeLe
  assumeNe_sound := fun h1 h2 _ => ⟨h1, h2⟩

end Diva.AbsInt
