import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨11, "sum"⟩ (.lam ⟨7, "a"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.ite (.binop .gt (.var ⟨7, "a"⟩) (.int 0)) (.binop .lt (.var ⟨7, "a"⟩) (.int 100)) (.bool false))) (.letin ⟨8, "p"⟩ (.record [(.var ⟨7, "a"⟩), (.int 2)]) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨8, "p"⟩) 0) (.field (.var ⟨8, "p"⟩) 0)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨8, "p"⟩) 1)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))) (.letin ⟨17, "bump"⟩ (.lam ⟨13, "a"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.ite (.binop .gt (.var ⟨13, "a"⟩) (.int 0)) (.binop .lt (.var ⟨13, "a"⟩) (.int 100)) (.bool false))) (.letin ⟨14, "q"⟩ (.record [(.var ⟨13, "a"⟩), (.int 1)]) (.letin ⟨16, "q"⟩ (.setField (.var ⟨14, "q"⟩) 0 (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨14, "q"⟩) 0) (.int 1)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.field (.var ⟨16, "q"⟩) 0))))) (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨11, "sum"⟩) (.int 10)) (.app (.var ⟨17, "bump"⟩) (.int 1))) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨7, "a"⟩, { int := (.ofItv (.range (.fin 10) (.fin 10))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨13, "a"⟩, { int := (.ofItv (.range (.fin 1) (.fin 1))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
