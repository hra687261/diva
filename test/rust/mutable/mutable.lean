import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨20, "sum_to"⟩ (.lam ⟨8, "n"⟩ (.letin ⟨9, "s"⟩ (.int 0) (.letin ⟨17, "%join"⟩ (.lam ⟨10, "s"⟩ (.letin ⟨12, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨10, "s"⟩) (.var ⟨8, "n"⟩)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨14, "n"⟩ (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨8, "n"⟩) (.int 1)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨16, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨12, "s"⟩) (.var ⟨14, "n"⟩)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨16, "s"⟩))))) (.ite (.binop .gt (.var ⟨8, "n"⟩) (.int 3)) (.letin ⟨19, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨9, "s"⟩) (.int 100)) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨17, "%join"⟩) (.var ⟨19, "s"⟩))) (.app (.var ⟨17, "%join"⟩) (.var ⟨9, "s"⟩)))))) (.letin ⟨21, "x"⟩ (.int 10) (.letin ⟨23, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨21, "x"⟩) (.int 3)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨28, "x"⟩ (.letin ⟨24, "%a"⟩ (.var ⟨23, "x"⟩) (.letin ⟨25, "%b"⟩ (.int 7) (.letin ⟨27, "_"⟩ (.letin ⟨4, "%r"⟩ (.binop .div (.var ⟨24, "%a"⟩) (.var ⟨25, "%b"⟩)) (.letin ⟨26, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.binop .mod (.var ⟨24, "%a"⟩) (.var ⟨25, "%b"⟩))))) (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨20, "sum_to"⟩) (.int 5)) (.var ⟨28, "x"⟩)) (.letin ⟨29, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨8, "n"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨10, "s"⟩, { int := (.ofItv (.range (.fin 100) (.fin 100))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
