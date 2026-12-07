import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨9, "add"⟩ (.lam ⟨6, "x"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨6, "x"⟩)) (.binop .lt (.var ⟨6, "x"⟩) (.int 100)) (.bool false))) (.letin ⟨7, "r"⟩ (.ref 0 (.int 1)) (.letin ⟨8, "_"⟩ (.assign (.var ⟨7, "r"⟩) (.binop .add (.deref (.var ⟨7, "r"⟩)) (.var ⟨6, "x"⟩))) (.deref (.var ⟨7, "r"⟩)))))) (.var ⟨9, "add"⟩))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨6, "x"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.cell 0, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
