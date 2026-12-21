/-!
# Bit operations on integers (trusted)

Two's complement on `Int`: `-[n+1]`, that is `-n - 1`, has the bits of `n` inverted, with
`1`s on the left without end. The lemmas bound the results.
-/

namespace Diva.Bits

/-- The bits of `m` that aren't in `n`. -/
def ldiff (m n : Nat) : Nat := Nat.bitwise (fun a b => a && !b) m n

/-- `x & y`. -/
def land : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m &&& n)
  | .ofNat m, .negSucc n => .ofNat (ldiff m n)
  | .negSucc m, .ofNat n => .ofNat (ldiff n m)
  | .negSucc m, .negSucc n => .negSucc (m ||| n)

/-- `x | y`. -/
def lor : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m ||| n)
  | .ofNat m, .negSucc n => .negSucc (ldiff n m)
  | .negSucc m, .ofNat n => .negSucc (ldiff m n)
  | .negSucc m, .negSucc n => .negSucc (m &&& n)

/-- `x ^ y`. -/
def lxor : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m ^^^ n)
  | .ofNat m, .negSucc n => .negSucc (m ^^^ n)
  | .negSucc m, .ofNat n => .negSucc (m ^^^ n)
  | .negSucc m, .negSucc n => .ofNat (m ^^^ n)

/-! ## Bounds -/

theorem ldiff_le (m n : Nat) : ldiff m n ≤ m := by
  apply Nat.le_of_testBit
  intro i h
  rw [ldiff, Nat.testBit_bitwise (f := fun a b => a && !b) rfl, Bool.and_eq_true] at h
  exact h.1

/-- `x` is in `[-2^k, 2^k)`: it fits in `k + 1` bits. -/
def InBits (k : Nat) (x : Int) : Prop := -2 ^ k ≤ x ∧ x < 2 ^ k

theorem inBits_ofNat {k m : Nat} : InBits k (.ofNat m) ↔ m < 2 ^ k := by
  simp only [InBits, Int.ofNat_eq_natCast]
  constructor
  · intro h
    exact Int.ofNat_lt.mp (by simpa using h.2)
  · intro h
    have h' : (m : Int) < (2 ^ k : Nat) := Int.ofNat_lt.mpr h
    have hp : (0 : Int) ≤ (2 ^ k : Nat) := Int.natCast_nonneg _
    simp only [Int.natCast_pow, Int.cast_ofNat_Int] at h' hp
    omega

theorem inBits_negSucc {k m : Nat} : InBits k (.negSucc m) ↔ m < 2 ^ k := by
  simp only [InBits, Int.negSucc_eq]
  have hp : (0 : Int) ≤ (2 ^ k : Nat) := Int.natCast_nonneg _
  have e : ((2 ^ k : Nat) : Int) = 2 ^ k := by simp
  constructor
  · intro h
    have : (m : Int) < (2 ^ k : Nat) := by omega
    exact Int.ofNat_lt.mp this
  · intro h
    have : (m : Int) < (2 ^ k : Nat) := Int.ofNat_lt.mpr h
    omega

/-- In `k + 1` bits, `x & y` fits too. -/
theorem land_inBits {k : Nat} {x y : Int} (hx : InBits k x) (hy : InBits k y) :
    InBits k (land x y) := by
  cases x <;> cases y <;>
    simp only [land, inBits_ofNat, inBits_negSucc] at hx hy ⊢
  · exact Nat.and_lt_two_pow _ hy
  · exact Nat.lt_of_le_of_lt (ldiff_le _ _) hx
  · exact Nat.lt_of_le_of_lt (ldiff_le _ _) hy
  · exact Nat.or_lt_two_pow hx hy

/-- In `k + 1` bits, `x | y` fits too. -/
theorem lor_inBits {k : Nat} {x y : Int} (hx : InBits k x) (hy : InBits k y) :
    InBits k (lor x y) := by
  cases x <;> cases y <;>
    simp only [lor, inBits_ofNat, inBits_negSucc] at hx hy ⊢
  · exact Nat.or_lt_two_pow hx hy
  · exact Nat.lt_of_le_of_lt (ldiff_le _ _) hy
  · exact Nat.lt_of_le_of_lt (ldiff_le _ _) hx
  · exact Nat.and_lt_two_pow _ hy

/-- In `k + 1` bits, `x ^ y` fits too. -/
theorem lxor_inBits {k : Nat} {x y : Int} (hx : InBits k x) (hy : InBits k y) :
    InBits k (lxor x y) := by
  cases x <;> cases y <;>
    simp only [lxor, inBits_ofNat, inBits_negSucc] at hx hy ⊢ <;>
    exact Nat.xor_lt_two_pow hx hy

/-- With `0 ≤ y`: `0 ≤ x & y ≤ y`. -/
theorem land_le_right {x y : Int} (hy : 0 ≤ y) : 0 ≤ land x y ∧ land x y ≤ y := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hy
  cases x with
  | ofNat m =>
    have := @Nat.and_le_right m n
    simp only [land, Int.ofNat_eq_natCast]
    omega
  | negSucc m =>
    have := ldiff_le n m
    simp only [land, Int.ofNat_eq_natCast]
    omega

/-- With `0 ≤ x`: `0 ≤ x & y ≤ x`. -/
theorem land_le_left {x y : Int} (hx : 0 ≤ x) : 0 ≤ land x y ∧ land x y ≤ x := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hx
  cases y with
  | ofNat n =>
    have := @Nat.and_le_left m n
    simp only [land, Int.ofNat_eq_natCast]
    omega
  | negSucc n =>
    have := ldiff_le m n
    simp only [land, Int.ofNat_eq_natCast]
    omega

/-- With `0 ≤ x` and `0 ≤ y`: `x ≤ x | y` and `y ≤ x | y`. -/
theorem le_lor {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) : x ≤ lor x y ∧ y ≤ lor x y := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hx
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hy
  have h1 := @Nat.left_le_or m n
  have h2 := @Nat.right_le_or m n
  simp only [lor, Int.ofNat_eq_natCast]
  omega

/-- With `0 ≤ x` and `0 ≤ y`: `0 ≤ x ^ y`. -/
theorem lxor_nonneg {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ lxor x y := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hx
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hy
  simp only [lxor, Int.ofNat_eq_natCast]
  omega

/-! ## Shifts -/

/-- `x << k` is `x * 2^k`. -/
theorem shl_eq (x : Int) (k : Nat) : x <<< k = x * 2 ^ k := Int.shiftLeft_eq x k

/-- `x >> k` is `x / 2^k`, rounded down. -/
theorem shr_eq (x : Int) (k : Nat) : x >>> k = x / 2 ^ k := by
  rw [Int.shiftRight_eq_div_pow]
  simp

theorem shr_mono {x y : Int} (k : Nat) (h : x ≤ y) : x >>> k ≤ y >>> k := by
  rw [shr_eq, shr_eq]
  exact Int.ediv_le_ediv (Int.pow_pos (by decide)) h

/-- `x >> l` is `(x >> k) / 2^(l - k)`. -/
private theorem shr_shr (x : Int) {k l : Nat} (h : k ≤ l) :
    x >>> l = (x >>> k) / 2 ^ (l - k) := by
  rw [shr_eq, shr_eq, Int.ediv_ediv_of_nonneg (Int.pow_nonneg (by decide)), ← Int.pow_add,
    Nat.add_sub_cancel' h]

/-- With `0 ≤ x`, a larger shift gives a smaller result, down to `0`. -/
theorem shr_anti_nonneg {x : Int} {k l : Nat} (hx : 0 ≤ x) (h : k ≤ l) :
    0 ≤ x >>> l ∧ x >>> l ≤ x >>> k := by
  have hy : 0 ≤ x >>> k := by
    rw [shr_eq]
    exact Int.ediv_nonneg hx (Int.pow_nonneg (by decide))
  rw [shr_shr x h]
  exact ⟨Int.ediv_nonneg hy (Int.pow_nonneg (by decide)), Int.ediv_le_self _ hy⟩

/-- With `x < 0`, a larger shift gives a larger result, up to `-1`. -/
theorem shr_mono_neg {x : Int} {k l : Nat} (hx : x < 0) (h : k ≤ l) :
    x >>> k ≤ x >>> l ∧ x >>> l < 0 := by
  have hc : (0 : Int) < 2 ^ (l - k) := Int.pow_pos (by decide)
  have hy : x >>> k < 0 := by
    rw [shr_eq]
    exact Int.ediv_neg_of_neg_of_pos hx (Int.pow_pos (by decide))
  rw [shr_shr x h]
  refine ⟨(Int.le_ediv_iff_mul_le hc).mpr ?_, Int.ediv_neg_of_neg_of_pos hy hc⟩
  have := (Int.mul_le_mul_left_of_neg hy).mpr (show (1 : Int) ≤ 2 ^ (l - k) by omega)
  omega

end Diva.Bits
