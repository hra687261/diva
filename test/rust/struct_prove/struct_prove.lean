import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨12, "sum"⟩ (.lam ⟨8, "a"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.ite (.binop .gt (.var ⟨8, "a"⟩) (.int 0)) (.binop .lt (.var ⟨8, "a"⟩) (.int 100)) (.bool false))) (.letin ⟨9, "p"⟩ (.record [(.var ⟨8, "a"⟩), (.int 2)]) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨9, "p"⟩) 0) (.field (.var ⟨9, "p"⟩) 0)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨9, "p"⟩) 1)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))) (.letin ⟨18, "bump"⟩ (.lam ⟨14, "a"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.ite (.binop .gt (.var ⟨14, "a"⟩) (.int 0)) (.binop .lt (.var ⟨14, "a"⟩) (.int 100)) (.bool false))) (.letin ⟨15, "q"⟩ (.record [(.var ⟨14, "a"⟩), (.int 1)]) (.letin ⟨17, "q"⟩ (.setField (.var ⟨15, "q"⟩) 0 (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨15, "q"⟩) 0) (.int 1)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.field (.var ⟨17, "q"⟩) 0))))) (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨12, "sum"⟩) (.int 10)) (.app (.var ⟨18, "bump"⟩) (.int 1))) (.letin ⟨20, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨8, "a"⟩, { int := (.ofItv (.range (.fin 10) (.fin 10))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨14, "a"⟩, { int := (.ofItv (.range (.fin 1) (.fin 1))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
