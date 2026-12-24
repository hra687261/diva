import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨0, "u"⟩ (.int 4294967295) (.letin ⟨1, "u"⟩ (.binop .mod (.binop .add (.binop .add (.var ⟨0, "u"⟩) (.binop .mod (.binop .add (.int 1) (.int 4294967296)) (.int 4294967296))) (.int 4294967296)) (.int 4294967296)) (.letin ⟨2, "big"⟩ (.int 300) (.letin ⟨4, "c"⟩ (.letin ⟨3, "%c"⟩ (.binop .mod (.binop .add (.binop .mod (.var ⟨2, "big"⟩) (.int 256)) (.int 256)) (.int 256)) (.ite (.binop .le (.var ⟨3, "%c"⟩) (.int 127)) (.var ⟨3, "%c"⟩) (.binop .sub (.var ⟨3, "%c"⟩) (.int 256)))) (.letin ⟨5, "%c"⟩ (.binop .mod (.binop .add (.binop .add (.var ⟨1, "u"⟩) (.binop .mod (.binop .add (.var ⟨4, "c"⟩) (.int 4294967296)) (.int 4294967296))) (.int 4294967296)) (.int 4294967296)) (.ite (.binop .le (.var ⟨5, "%c"⟩) (.int 2147483647)) (.var ⟨5, "%c"⟩) (.binop .sub (.var ⟨5, "%c"⟩) (.int 4294967296))))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := []

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
