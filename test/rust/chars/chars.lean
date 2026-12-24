import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨2, "next"⟩ (.lam ⟨0, "c"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "c"⟩) (.int 1)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4294967295)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letin ⟨5, "upper"⟩ (.lam ⟨3, "b"⟩ (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨3, "b"⟩) (.int 32)) (.letin ⟨4, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 255)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letin ⟨6, "a"⟩ (.int 97) (.letin ⟨7, "big"⟩ (.binop .mod (.binop .add (.int 233) (.int 256)) (.int 256)) (.letin ⟨8, "z"⟩ (.ite (.ite (.binop .eq (.app (.var ⟨5, "upper"⟩) (.int 122)) (.int 90)) (.binop .lt (.var ⟨6, "a"⟩) (.int 98)) (.bool false)) (.int 1) (.int 0)) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .sub (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .sub (.letin ⟨9, "%c"⟩ (.app (.var ⟨2, "next"⟩) (.var ⟨6, "a"⟩)) (.ite (.binop .le (.var ⟨9, "%c"⟩) (.int 2147483647)) (.var ⟨9, "%c"⟩) (.binop .sub (.var ⟨9, "%c"⟩) (.int 4294967296)))) (.int 90)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨7, "big"⟩)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.int 200)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨8, "z"⟩)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "c"⟩, { int := (.ofItv (.range (.fin 97) (.fin 97))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨3, "b"⟩, { int := (.ofItv (.range (.fin 122) (.fin 122))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
