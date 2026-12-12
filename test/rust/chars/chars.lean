import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨8, "next"⟩ (.lam ⟨6, "c"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨6, "c"⟩) (.int 1)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4294967295)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letin ⟨11, "upper"⟩ (.lam ⟨9, "b"⟩ (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨9, "b"⟩) (.int 32)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 255)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letin ⟨12, "a"⟩ (.int 97) (.letin ⟨13, "big"⟩ (.binop .mod (.binop .add (.int 233) (.int 256)) (.int 256)) (.letin ⟨14, "z"⟩ (.ite (.ite (.binop .eq (.app (.var ⟨11, "upper"⟩) (.int 122)) (.int 90)) (.binop .lt (.var ⟨12, "a"⟩) (.int 98)) (.bool false)) (.int 1) (.int 0)) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .sub (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .sub (.letin ⟨15, "%c"⟩ (.app (.var ⟨8, "next"⟩) (.var ⟨12, "a"⟩)) (.ite (.binop .le (.var ⟨15, "%c"⟩) (.int 2147483647)) (.var ⟨15, "%c"⟩) (.binop .sub (.var ⟨15, "%c"⟩) (.int 4294967296)))) (.int 90)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨13, "big"⟩)) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.int 200)) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨14, "z"⟩)) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨6, "c"⟩, { int := (.ofItv (.range (.fin 97) (.fin 97))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨9, "b"⟩, { int := (.ofItv (.range (.fin 122) (.fin 122))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
