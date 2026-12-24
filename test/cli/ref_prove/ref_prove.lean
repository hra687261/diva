import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨3, "add"⟩ (.lam ⟨0, "x"⟩ (.letin ⟨-2, "%requires"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨0, "x"⟩)) (.binop .lt (.var ⟨0, "x"⟩) (.int 100)) (.bool false))) (.letin ⟨1, "r"⟩ (.ref 0 (.int 1)) (.letin ⟨2, "_"⟩ (.assign (.var ⟨1, "r"⟩) (.binop .add (.deref (.var ⟨1, "r"⟩)) (.var ⟨0, "x"⟩))) (.deref (.var ⟨1, "r"⟩)))))) (.var ⟨3, "add"⟩))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "x"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.cell 0, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
