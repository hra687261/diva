import Diva.Verify.Formula

/-!
# Simplifying formulas

`simplify p` is a smaller formula with the same meaning as `p` (`simplify_sound`). The
proof obligations of `vc` go through it before `diva prove` prints them.

The rules so far: `True` and `False` disappear from `∧`, `∨`, `→`, `↔` and `¬`, and a
numbered integer or value whose formula is `True` disappears. An equality of values written
out with `[]`, `::` and integers is decided. An operation or a comparison on integers written out
is computed.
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

/-- `forallInt h p`, or `True` if `p` is `True` or `h` is `False`. -/
def mkAllTmp : Formula → Formula → Formula
  | _, tt => tt
  | ff, _ => tt
  | h, p => forallInt h p

/-- `forallVal h p`, or `True` if `p` is `True` or `h` is `False`. -/
def mkAllVal : Formula → Formula → Formula
  | _, tt => tt
  | ff, _ => tt
  | h, p => forallVal h p

/-- `a = b` on values. It is decided when both sides are written out with `[]`, `::` or an
    integer. -/
def mkVeq : VTerm → VTerm → Formula
  | .nil, .nil => tt
  | .cons a b, .cons c d => mkAnd (mkVeq a c) (mkVeq b d)
  | .int a, .int b => eq a b
  | .nil, .cons .. | .cons .., .nil | .nil, .int _ | .int _, .nil | .cons .., .int _
  | .int _, .cons .. => ff
  | a, b => veq a b

/-- `t` with each operation on two integers written out computed, such as `65 % 256`. -/
def Term.fold : Term → Term
  | .add a b => match a.fold, b.fold with
    | .lit m, .lit n => .lit (m + n)
    | a, b => .add a b
  | .sub a b => match a.fold, b.fold with
    | .lit m, .lit n => .lit (m - n)
    | a, b => .sub a b
  | .mul a b => match a.fold, b.fold with
    | .lit m, .lit n => .lit (m * n)
    | a, b => .mul a b
  | .div a b => match a.fold, b.fold with
    | .lit m, .lit n => .lit (m.tdiv n)
    | a, b => .div a b
  | .mod a b => match a.fold, b.fold with
    | .lit m, .lit n => .lit (m.tmod n)
    | a, b => .mod a b
  | t => t

/-- `a = b`, decided if both sides are integers written out. -/
def mkEq (a b : Term) : Formula :=
  match a.fold, b.fold with
  | .lit m, .lit n => if m = n then tt else ff
  | a, b => eq a b

/-- `a ≤ b`, decided if both sides are integers written out. -/
def mkLe (a b : Term) : Formula :=
  match a.fold, b.fold with
  | .lit m, .lit n => if m ≤ n then tt else ff
  | a, b => le a b

/-- `a < b`, decided if both sides are integers written out. -/
def mkLt (a b : Term) : Formula :=
  match a.fold, b.fold with
  | .lit m, .lit n => if m < n then tt else ff
  | a, b => lt a b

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
  | forallInt h p => mkAllTmp (simplify h) (simplify p)
  | forallVal h p => mkAllVal (simplify h) (simplify p)
  | forallStore h p => forallStore (simplify h) (simplify p)
  | veq a b => mkVeq a b
  | eq a b => mkEq a b
  | le a b => mkLe a b
  | lt a b => mkLt a b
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

theorem mkVeq_denote (ρ : Env) : ∀ a b : VTerm, (mkVeq a b).denote ρ ↔ a.denote ρ = b.denote ρ
  | .cons a b, .cons c d => by
    rw [mkVeq, mkAnd_denote, mkVeq_denote ρ a c, mkVeq_denote ρ b d]
    simp [VTerm.denote]
  | .nil, .nil => by simp [mkVeq, denote, VTerm.denote]
  | .int a, .int b => by simp [mkVeq, denote, VTerm.denote]
  | .nil, .cons .. | .cons .., .nil | .nil, .int _ | .int _, .nil | .cons .., .int _
  | .int _, .cons .. => by simp [mkVeq, denote, VTerm.denote]
  | .var _, _ | .tmp _, _ | .nil, .var _ | .nil, .tmp _ | .cons .., .var _ | .cons .., .tmp _
  | .int _, .var _ | .int _, .tmp _ | .ref _, _ | .nil, .ref _ | .cons .., .ref _
  | .int _, .ref _ | .unit, _ | .nil, .unit | .cons .., .unit | .int _, .unit
  | .bool _, _ | .nil, .bool _ | .cons .., .bool _ | .int _, .bool _ => by simp [mkVeq, denote]

theorem Term.fold_denote (ρ : Env) : ∀ t : Term, t.fold.denote ρ = t.denote ρ
  | .add a b => by
    have ha := Term.fold_denote ρ a
    have hb := Term.fold_denote ρ b
    simp only [Term.fold]
    split <;> simp_all [Term.denote]
  | .sub a b => by
    have ha := Term.fold_denote ρ a
    have hb := Term.fold_denote ρ b
    simp only [Term.fold]
    split <;> simp_all [Term.denote]
  | .mul a b => by
    have ha := Term.fold_denote ρ a
    have hb := Term.fold_denote ρ b
    simp only [Term.fold]
    split <;> simp_all [Term.denote]
  | .div a b => by
    have ha := Term.fold_denote ρ a
    have hb := Term.fold_denote ρ b
    simp only [Term.fold]
    split <;> simp_all [Term.denote]
  | .mod a b => by
    have ha := Term.fold_denote ρ a
    have hb := Term.fold_denote ρ b
    simp only [Term.fold]
    split <;> simp_all [Term.denote]
  | .var _ | .tmp _ | .lit _ | .len _ => rfl

theorem mkEq_denote (ρ : Env) (a b : Term) : (mkEq a b).denote ρ ↔ a.denote ρ = b.denote ρ := by
  rw [← Term.fold_denote ρ a, ← Term.fold_denote ρ b]
  unfold mkEq
  split <;> simp_all [denote, Term.denote, apply_ite (denote ρ)]

theorem mkLe_denote (ρ : Env) (a b : Term) : (mkLe a b).denote ρ ↔ a.denote ρ ≤ b.denote ρ := by
  rw [← Term.fold_denote ρ a, ← Term.fold_denote ρ b]
  unfold mkLe
  split <;> simp_all [denote, Term.denote, apply_ite (denote ρ)]

theorem mkLt_denote (ρ : Env) (a b : Term) : (mkLt a b).denote ρ ↔ a.denote ρ < b.denote ρ := by
  rw [← Term.fold_denote ρ a, ← Term.fold_denote ρ b]
  unfold mkLt
  split <;> simp_all [denote, Term.denote, apply_ite (denote ρ)]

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
    have hb : (fun (vs : List Value) => (simplify body).denote (ρ.setInts ps (vs.map toInt))) =
        (fun (vs : List Value) => body.denote (ρ.setInts ps (vs.map toInt))) := by
      funext vs
      exact propext (simplify_sound body (ρ.setInts ps (vs.map toInt)))
    simp only [simplify, denote, hb]
    exact simplify_sound rest _
  | forallInt h p, ρ => by
    rw [simplify, mkAllTmp_denote]
    exact forall_congr' fun n =>
      imp_congr (simplify_sound h (ρ.push n)) (simplify_sound p (ρ.push n))
  | forallVal h p, ρ => by
    rw [simplify, mkAllVal_denote]
    exact forall_congr' fun v =>
      imp_congr (simplify_sound h (ρ.pushV v)) (simplify_sound p (ρ.pushV v))
  | forallStore h p, ρ => by
    rw [simplify]
    exact forall_congr' fun μ =>
      imp_congr (simplify_sound h (ρ.pushS μ)) (simplify_sound p (ρ.pushS μ))
  | veq a b, ρ => by rw [simplify, mkVeq_denote]; rfl
  | eq a b, ρ => by rw [simplify, mkEq_denote]; rfl
  | le a b, ρ => by rw [simplify, mkLe_denote]; rfl
  | lt a b, ρ => by rw [simplify, mkLt_denote]; rfl
  | tt, _ | ff, _ | bvar _, _ | app _ _, _
  | isList _, _ => Iff.rfl
  | isInt _, _ => Iff.rfl
  | ok _ _, _ | gives _ _ _, _ | isCtor _, _ | vok _, _ | vgives _ _, _ | appS _ _ _, _
  | seq _ _, _ => Iff.rfl

end Diva.Formula
