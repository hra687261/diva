import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨8, "swap"⟩ (.lam ⟨6, "p"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.ite (.ite (.binop .le (.int 0) (.field (.var ⟨6, "p"⟩) 0)) (.binop .le (.field (.var ⟨6, "p"⟩) 0) (.int 10)) (.bool false)) (.ite (.binop .le (.int 0) (.field (.var ⟨6, "p"⟩) 1)) (.binop .le (.field (.var ⟨6, "p"⟩) 1) (.int 10)) (.bool false)) (.bool false))) (.letin ⟨7, "q"⟩ (.record (.cons (.field (.var ⟨6, "p"⟩) 1) (.cons (.field (.var ⟨6, "p"⟩) 0) .nil))) (.var ⟨7, "q"⟩)))) (.letin ⟨10, "p"⟩ (.record (.cons (.int 1) (.cons (.int 2) .nil))) (.letin ⟨11, "q"⟩ (.app (.var ⟨8, "swap"⟩) (.var ⟨10, "p"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .mul (.field (.var ⟨11, "q"⟩) 1) (.int 10)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨11, "q"⟩) 0)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨6, "p"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, record := true, fields := some [{ int := (.ofItv (.range (.fin 1) (.fin 1))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }, { int := (.ofItv (.range (.fin 2) (.fin 2))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }], len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
