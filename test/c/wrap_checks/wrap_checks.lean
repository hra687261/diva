import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨8, "u"⟩ (.int 4294967295) (.letin ⟨9, "u"⟩ (.binop .mod (.binop .add (.binop .add (.var ⟨8, "u"⟩) (.binop .mod (.binop .add (.int 1) (.int 4294967296)) (.int 4294967296))) (.int 4294967296)) (.int 4294967296)) (.letin ⟨10, "big"⟩ (.int 300) (.letin ⟨12, "c"⟩ (.letin ⟨11, "%c"⟩ (.binop .mod (.binop .add (.binop .mod (.var ⟨10, "big"⟩) (.int 256)) (.int 256)) (.int 256)) (.ite (.binop .le (.var ⟨11, "%c"⟩) (.int 127)) (.var ⟨11, "%c"⟩) (.binop .sub (.var ⟨11, "%c"⟩) (.int 256)))) (.letin ⟨13, "%c"⟩ (.binop .mod (.binop .add (.binop .add (.var ⟨9, "u"⟩) (.binop .mod (.binop .add (.var ⟨12, "c"⟩) (.int 4294967296)) (.int 4294967296))) (.int 4294967296)) (.int 4294967296)) (.ite (.binop .le (.var ⟨13, "%c"⟩) (.int 2147483647)) (.var ⟨13, "%c"⟩) (.binop .sub (.var ⟨13, "%c"⟩) (.int 4294967296))))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := []

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
