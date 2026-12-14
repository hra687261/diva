import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨9, "next"⟩ (.lam ⟨7, "c"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨7, "c"⟩) (.int 1)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4294967295)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letin ⟨12, "upper"⟩ (.lam ⟨10, "b"⟩ (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨10, "b"⟩) (.int 32)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 255)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letin ⟨13, "a"⟩ (.int 97) (.letin ⟨14, "big"⟩ (.binop .mod (.binop .add (.int 233) (.int 256)) (.int 256)) (.letin ⟨15, "z"⟩ (.ite (.ite (.binop .eq (.app (.var ⟨12, "upper"⟩) (.int 122)) (.int 90)) (.binop .lt (.var ⟨13, "a"⟩) (.int 98)) (.bool false)) (.int 1) (.int 0)) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .sub (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .sub (.letin ⟨16, "%c"⟩ (.app (.var ⟨9, "next"⟩) (.var ⟨13, "a"⟩)) (.ite (.binop .le (.var ⟨16, "%c"⟩) (.int 2147483647)) (.var ⟨16, "%c"⟩) (.binop .sub (.var ⟨16, "%c"⟩) (.int 4294967296)))) (.int 90)) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨14, "big"⟩)) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.int 200)) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨15, "z"⟩)) (.letin ⟨20, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨7, "c"⟩, { int := (.ofItv (.range (.fin 97) (.fin 97))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨10, "b"⟩, { int := (.ofItv (.range (.fin 122) (.fin 122))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
