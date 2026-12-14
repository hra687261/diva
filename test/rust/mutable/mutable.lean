import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨19, "sum_to"⟩ (.lam ⟨7, "n"⟩ (.letin ⟨8, "s"⟩ (.int 0) (.letin ⟨16, "%join"⟩ (.lam ⟨9, "s"⟩ (.letin ⟨11, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨9, "s"⟩) (.var ⟨7, "n"⟩)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨13, "n"⟩ (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨7, "n"⟩) (.int 1)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨15, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨11, "s"⟩) (.var ⟨13, "n"⟩)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨15, "s"⟩))))) (.ite (.binop .gt (.var ⟨7, "n"⟩) (.int 3)) (.letin ⟨18, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨8, "s"⟩) (.int 100)) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨16, "%join"⟩) (.var ⟨18, "s"⟩))) (.app (.var ⟨16, "%join"⟩) (.var ⟨8, "s"⟩)))))) (.letin ⟨20, "x"⟩ (.int 10) (.letin ⟨22, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨20, "x"⟩) (.int 3)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨27, "x"⟩ (.letin ⟨23, "%a"⟩ (.var ⟨22, "x"⟩) (.letin ⟨24, "%b"⟩ (.int 7) (.letin ⟨26, "_"⟩ (.letin ⟨4, "%r"⟩ (.binop .div (.var ⟨23, "%a"⟩) (.var ⟨24, "%b"⟩)) (.letin ⟨25, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.binop .mod (.var ⟨23, "%a"⟩) (.var ⟨24, "%b"⟩))))) (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨19, "sum_to"⟩) (.int 5)) (.var ⟨27, "x"⟩)) (.letin ⟨28, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨7, "n"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨9, "s"⟩, { int := (.ofItv (.range (.fin 100) (.fin 100))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
