import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨12, "sum_to"⟩ (.lam ⟨0, "n"⟩ (.letin ⟨1, "s"⟩ (.int 0) (.letin ⟨9, "%join"⟩ (.lam ⟨2, "s"⟩ (.letin ⟨4, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨2, "s"⟩) (.var ⟨0, "n"⟩)) (.letin ⟨3, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨6, "n"⟩ (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨0, "n"⟩) (.int 1)) (.letin ⟨5, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨8, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨4, "s"⟩) (.var ⟨6, "n"⟩)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨8, "s"⟩))))) (.ite (.binop .gt (.var ⟨0, "n"⟩) (.int 3)) (.letin ⟨11, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨1, "s"⟩) (.int 100)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨9, "%join"⟩) (.var ⟨11, "s"⟩))) (.app (.var ⟨9, "%join"⟩) (.var ⟨1, "s"⟩)))))) (.letin ⟨13, "x"⟩ (.int 10) (.letin ⟨15, "x"⟩ (.letin ⟨-5, "%r"⟩ (.binop .mul (.var ⟨13, "x"⟩) (.int 3)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨20, "x"⟩ (.letin ⟨16, "%a"⟩ (.var ⟨15, "x"⟩) (.letin ⟨17, "%b"⟩ (.int 7) (.letin ⟨19, "_"⟩ (.letin ⟨-5, "%r"⟩ (.binop .div (.var ⟨16, "%a"⟩) (.var ⟨17, "%b"⟩)) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.binop .mod (.var ⟨16, "%a"⟩) (.var ⟨17, "%b"⟩))))) (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨12, "sum_to"⟩) (.int 5)) (.var ⟨20, "x"⟩)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "n"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨2, "s"⟩, { int := (.ofItv (.range (.fin 100) (.fin 100))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
