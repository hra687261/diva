import Diva.Verify.Formula

/-!
# Simplifying formulas

`simplify p` is a smaller formula with the same meaning as `p` (`simplify_sound`). The
proof obligations of `vc` go through it before `diva prove` prints them.

The rules so far: `True` and `False` disappear from `∧`, `∨`, `→`, `↔` and `¬`, and a
numbered integer or value whose formula is `True` disappears.
-/

namespace Diva.Formula

/-- `p ∧ q`, without `True` and `False`. -/
def mkAnd : Formula → Formula → Formula
  | tt, q => q
  | p, tt => p
  | ff, _ => ff
  | _, ff => ff
  | p, q => and p q

/-- `p ∨ q`, without `True` and `False`. -/
def mkOr : Formula → Formula → Formula
  | tt, _ => tt
  | _, tt => tt
  | ff, q => q
  | p, ff => p
  | p, q => or p q

/-- `¬ p`, without `True` and `False`. -/
def mkNot : Formula → Formula
  | tt => ff
  | ff => tt
  | p => not p

/-- `p → q`, without `True` and `False`. -/
def mkImp : Formula → Formula → Formula
  | ff, _ => tt
  | _, tt => tt
  | tt, q => q
  | p, ff => mkNot p
  | p, q => imp p q

/-- `p ↔ q`, without `True`. -/
def mkIff : Formula → Formula → Formula
  | tt, q => q
  | p, tt => p
  | p, q => iff p q

/-- `allTmp h p`, or `True` if `p` is `True` or `h` is `False`. -/
def mkAllTmp : Formula → Formula → Formula
  | _, tt => tt
  | ff, _ => tt
  | h, p => allTmp h p

/-- `allVal h p`, or `True` if `p` is `True` or `h` is `False`. -/
def mkAllVal : Formula → Formula → Formula
  | _, tt => tt
  | ff, _ => tt
  | h, p => allVal h p

/-- `p` with the rules of this file applied everywhere. -/
def simplify : Formula → Formula
  | not p => mkNot (simplify p)
  | and p q => mkAnd (simplify p) (simplify q)
  | or p q => mkOr (simplify p) (simplify q)
  | imp p q => mkImp (simplify p) (simplify q)
  | iff p q => mkIff (simplify p) (simplify q)
  | allInt x p => allInt x (simplify p)
  | exInt x p => exInt x (simplify p)
  | allBool x p => allBool x (simplify p)
  | exBool x p => exBool x (simplify p)
  | letP k ps body rest => letP k ps (simplify body) (simplify rest)
  | allTmp h p => mkAllTmp (simplify h) (simplify p)
  | allVal h p => mkAllVal (simplify h) (simplify p)
  | p => p

/-! ## Soundness -/

theorem mkAnd_denote (ρ : Env) (p q : Formula) :
    (mkAnd p q).denote ρ ↔ p.denote ρ ∧ q.denote ρ := by
  unfold mkAnd
  split <;> simp [denote]

theorem mkOr_denote (ρ : Env) (p q : Formula) :
    (mkOr p q).denote ρ ↔ p.denote ρ ∨ q.denote ρ := by
  unfold mkOr
  split <;> simp [denote]

theorem mkNot_denote (ρ : Env) (p : Formula) : (mkNot p).denote ρ ↔ ¬ p.denote ρ := by
  unfold mkNot
  split <;> simp [denote]

theorem mkImp_denote (ρ : Env) (p q : Formula) :
    (mkImp p q).denote ρ ↔ (p.denote ρ → q.denote ρ) := by
  unfold mkImp
  split <;> simp [denote, mkNot_denote]

theorem mkIff_denote (ρ : Env) (p q : Formula) :
    (mkIff p q).denote ρ ↔ (p.denote ρ ↔ q.denote ρ) := by
  unfold mkIff
  split <;> simp [denote]

theorem mkAllTmp_denote (ρ : Env) (h p : Formula) :
    (mkAllTmp h p).denote ρ ↔ ∀ n : Int, h.denote (ρ.push n) → p.denote (ρ.push n) := by
  unfold mkAllTmp
  split <;> simp [denote]

theorem mkAllVal_denote (ρ : Env) (h p : Formula) :
    (mkAllVal h p).denote ρ ↔ ∀ v : Value, h.denote (ρ.pushV v) → p.denote (ρ.pushV v) := by
  unfold mkAllVal
  split <;> simp [denote]

/-- `simplify` keeps the meaning of a formula. -/
theorem simplify_sound : ∀ (p : Formula) (ρ : Env), (simplify p).denote ρ ↔ p.denote ρ
  | not p, ρ => by
    rw [simplify, mkNot_denote, simplify_sound p ρ]
    rfl
  | and p q, ρ => by
    rw [simplify, mkAnd_denote, simplify_sound p ρ, simplify_sound q ρ]
    rfl
  | or p q, ρ => by
    rw [simplify, mkOr_denote, simplify_sound p ρ, simplify_sound q ρ]
    rfl
  | imp p q, ρ => by
    rw [simplify, mkImp_denote, simplify_sound p ρ, simplify_sound q ρ]
    rfl
  | iff p q, ρ => by
    rw [simplify, mkIff_denote, simplify_sound p ρ, simplify_sound q ρ]
    rfl
  | allInt x p, ρ => forall_congr' fun n => simplify_sound p (ρ.setInt x n)
  | exInt x p, ρ => exists_congr fun n => simplify_sound p (ρ.setInt x n)
  | allBool x p, ρ => forall_congr' fun b => simplify_sound p (ρ.setBool x b)
  | exBool x p, ρ => exists_congr fun b => simplify_sound p (ρ.setBool x b)
  | letP k ps body rest, ρ => by
    have hb : (fun ns => (simplify body).denote (ρ.setInts ps ns)) =
        (fun ns => body.denote (ρ.setInts ps ns)) := by
      funext ns
      exact propext (simplify_sound body (ρ.setInts ps ns))
    simp only [simplify, denote, hb]
    exact simplify_sound rest _
  | allTmp h p, ρ => by
    rw [simplify, mkAllTmp_denote]
    exact forall_congr' fun n =>
      imp_congr (simplify_sound h (ρ.push n)) (simplify_sound p (ρ.push n))
  | allVal h p, ρ => by
    rw [simplify, mkAllVal_denote]
    exact forall_congr' fun v =>
      imp_congr (simplify_sound h (ρ.pushV v)) (simplify_sound p (ρ.pushV v))
  | tt, _ | ff, _ | bvar _, _ | eq _ _, _ | le _ _, _ | lt _ _, _ | app _ _, _
  | isList _, _ | veq _ _, _ => Iff.rfl

end Diva.Formula
