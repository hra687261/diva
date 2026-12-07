import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨8, "Lib.inc"⟩ (.lam ⟨6, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨6, "x"⟩) (.int 1)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letin ⟨10, "next"⟩ (.lam ⟨9, "x"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨9, "x"⟩)) (.binop .lt (.var ⟨9, "x"⟩) (.int 100)) (.bool false))) (.app (.var ⟨8, "Lib.inc"⟩) (.var ⟨9, "x"⟩)))) (.letin ⟨12, "_"⟩ (.app (.var ⟨10, "next"⟩) (.int 3)) .unit)))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨6, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨9, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
