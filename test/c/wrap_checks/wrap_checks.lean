import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨7, "u"⟩ (.int 4294967295) (.letin ⟨8, "u"⟩ (.binop .mod (.binop .add (.binop .add (.var ⟨7, "u"⟩) (.binop .mod (.binop .add (.int 1) (.int 4294967296)) (.int 4294967296))) (.int 4294967296)) (.int 4294967296)) (.letin ⟨9, "big"⟩ (.int 300) (.letin ⟨11, "c"⟩ (.letin ⟨10, "%c"⟩ (.binop .mod (.binop .add (.binop .mod (.var ⟨9, "big"⟩) (.int 256)) (.int 256)) (.int 256)) (.ite (.binop .le (.var ⟨10, "%c"⟩) (.int 127)) (.var ⟨10, "%c"⟩) (.binop .sub (.var ⟨10, "%c"⟩) (.int 256)))) (.letin ⟨12, "%c"⟩ (.binop .mod (.binop .add (.binop .add (.var ⟨8, "u"⟩) (.binop .mod (.binop .add (.var ⟨11, "c"⟩) (.int 4294967296)) (.int 4294967296))) (.int 4294967296)) (.int 4294967296)) (.ite (.binop .le (.var ⟨12, "%c"⟩) (.int 2147483647)) (.var ⟨12, "%c"⟩) (.binop .sub (.var ⟨12, "%c"⟩) (.int 4294967296))))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := []

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
