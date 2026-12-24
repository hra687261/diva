import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨2, "swap"⟩ (.lam ⟨0, "p"⟩ (.letin ⟨-2, "%requires"⟩ (.assert (.ite (.ite (.binop .le (.int 0) (.field (.var ⟨0, "p"⟩) 0)) (.binop .le (.field (.var ⟨0, "p"⟩) 0) (.int 10)) (.bool false)) (.ite (.binop .le (.int 0) (.field (.var ⟨0, "p"⟩) 1)) (.binop .le (.field (.var ⟨0, "p"⟩) 1) (.int 10)) (.bool false)) (.bool false))) (.letin ⟨1, "q"⟩ (.record [(.field (.var ⟨0, "p"⟩) 1), (.field (.var ⟨0, "p"⟩) 0)]) (.var ⟨1, "q"⟩)))) (.letin ⟨4, "p"⟩ (.record [(.int 1), (.int 2)]) (.letin ⟨5, "q"⟩ (.app (.var ⟨2, "swap"⟩) (.var ⟨4, "p"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .mul (.field (.var ⟨5, "q"⟩) 1) (.int 10)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.field (.var ⟨5, "q"⟩) 0)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "p"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, record := true, fields := some [{ int := (.ofItv (.range (.fin 1) (.fin 1))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }, { int := (.ofItv (.range (.fin 2) (.fin 2))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }], len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
