import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨10, "add"⟩ (.lam ⟨7, "x"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨7, "x"⟩)) (.binop .lt (.var ⟨7, "x"⟩) (.int 100)) (.bool false))) (.letin ⟨8, "r"⟩ (.ref 0 (.int 1)) (.letin ⟨9, "_"⟩ (.assign (.var ⟨8, "r"⟩) (.binop .add (.deref (.var ⟨8, "r"⟩)) (.var ⟨7, "x"⟩))) (.deref (.var ⟨8, "r"⟩)))))) (.var ⟨10, "add"⟩))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨7, "x"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.cell 0, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
