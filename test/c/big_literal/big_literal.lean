import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨1, "%c"⟩ (.binop .mod (.binop .add (.binop .mod (.letin ⟨-5, "%r"⟩ (.binop .sub (.int 0) (.int 2147483648)) (.letin ⟨0, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.int 4294967296)) (.int 4294967296)) (.int 4294967296)) (.ite (.binop .le (.var ⟨1, "%c"⟩) (.int 2147483647)) (.var ⟨1, "%c"⟩) (.binop .sub (.var ⟨1, "%c"⟩) (.int 4294967296))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := []

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
