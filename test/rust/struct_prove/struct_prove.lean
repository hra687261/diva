import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨10, "sum"⟩ (.lam ⟨6, "a"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.ite (.binop .gt (.var ⟨6, "a"⟩) (.int 0)) (.binop .lt (.var ⟨6, "a"⟩) (.int 100)) (.bool false))) (.letin ⟨7, "p"⟩ (.record (.cons (.var ⟨6, "a"⟩) (.cons (.int 2) .nil))) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨7, "p"⟩) 0) (.field (.var ⟨7, "p"⟩) 0)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨7, "p"⟩) 1)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))) (.letin ⟨16, "bump"⟩ (.lam ⟨12, "a"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.ite (.binop .gt (.var ⟨12, "a"⟩) (.int 0)) (.binop .lt (.var ⟨12, "a"⟩) (.int 100)) (.bool false))) (.letin ⟨13, "q"⟩ (.record (.cons (.var ⟨12, "a"⟩) (.cons (.int 1) .nil))) (.letin ⟨15, "q"⟩ (.setField (.var ⟨13, "q"⟩) 0 (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨13, "q"⟩) 0) (.int 1)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.field (.var ⟨15, "q"⟩) 0))))) (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨10, "sum"⟩) (.int 10)) (.app (.var ⟨16, "bump"⟩) (.int 1))) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨6, "a"⟩, { int := (.ofItv (.range (.fin 10) (.fin 10))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨12, "a"⟩, { int := (.ofItv (.range (.fin 1) (.fin 1))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
