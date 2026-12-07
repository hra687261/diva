import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨18, "sum_to"⟩ (.lam ⟨6, "n"⟩ (.letin ⟨7, "s"⟩ (.int 0) (.letin ⟨15, "%join"⟩ (.lam ⟨8, "s"⟩ (.letin ⟨10, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨8, "s"⟩) (.var ⟨6, "n"⟩)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨12, "n"⟩ (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨6, "n"⟩) (.int 1)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨14, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨10, "s"⟩) (.var ⟨12, "n"⟩)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨14, "s"⟩))))) (.ite (.binop .gt (.var ⟨6, "n"⟩) (.int 3)) (.letin ⟨17, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨7, "s"⟩) (.int 100)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨15, "%join"⟩) (.var ⟨17, "s"⟩))) (.app (.var ⟨15, "%join"⟩) (.var ⟨7, "s"⟩)))))) (.letin ⟨19, "x"⟩ (.int 10) (.letin ⟨21, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨19, "x"⟩) (.int 3)) (.letin ⟨20, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨26, "x"⟩ (.letin ⟨22, "%a"⟩ (.var ⟨21, "x"⟩) (.letin ⟨23, "%b"⟩ (.int 7) (.letin ⟨25, "_"⟩ (.letin ⟨4, "%r"⟩ (.binop .div (.var ⟨22, "%a"⟩) (.var ⟨23, "%b"⟩)) (.letin ⟨24, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.binop .mod (.var ⟨22, "%a"⟩) (.var ⟨23, "%b"⟩))))) (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨18, "sum_to"⟩) (.int 5)) (.var ⟨26, "x"⟩)) (.letin ⟨27, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨6, "n"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨8, "s"⟩, { int := (.ofItv (.range (.fin 100) (.fin 100))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
