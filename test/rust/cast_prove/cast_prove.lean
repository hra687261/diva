import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨2, "to_i8"⟩ (.lam ⟨0, "a"⟩ (.letin ⟨-2, "%requires"⟩ (.assert (.ite (.binop .ge (.var ⟨0, "a"⟩) (.int 128)) (.binop .lt (.var ⟨0, "a"⟩) (.int 256)) (.bool false))) (.letin ⟨1, "%c"⟩ (.binop .mod (.binop .add (.binop .mod (.var ⟨0, "a"⟩) (.int 256)) (.int 256)) (.int 256)) (.ite (.binop .le (.var ⟨1, "%c"⟩) (.int 127)) (.var ⟨1, "%c"⟩) (.binop .sub (.var ⟨1, "%c"⟩) (.int 256)))))) (.letin ⟨-5, "%r"⟩ (.binop .sub (.int 0) (.app (.var ⟨2, "to_i8"⟩) (.int 200))) (.letin ⟨4, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "a"⟩, { int := (.ofItv (.range (.fin 200) (.fin 200))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
