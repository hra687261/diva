import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨9, "to_i8"⟩ (.lam ⟨7, "a"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.ite (.binop .ge (.var ⟨7, "a"⟩) (.int 128)) (.binop .lt (.var ⟨7, "a"⟩) (.int 256)) (.bool false))) (.letin ⟨8, "%c"⟩ (.binop .mod (.binop .add (.binop .mod (.var ⟨7, "a"⟩) (.int 256)) (.int 256)) (.int 256)) (.ite (.binop .le (.var ⟨8, "%c"⟩) (.int 127)) (.var ⟨8, "%c"⟩) (.binop .sub (.var ⟨8, "%c"⟩) (.int 256)))))) (.letin ⟨4, "%r"⟩ (.binop .sub (.int 0) (.app (.var ⟨9, "to_i8"⟩) (.int 200))) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨7, "a"⟩, { int := (.ofItv (.range (.fin 200) (.fin 200))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
