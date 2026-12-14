import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨10, "next"⟩ (.lam ⟨8, "x"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.binop .le (.binop .sub (.var ⟨8, "x"⟩) (.int 1)) (.int 1000))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨8, "x"⟩) (.int 1)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨14, "ratio"⟩ (.lam ⟨12, "d"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.ite (.binop .le (.binop .sub (.int 0) (.int 8)) (.var ⟨12, "d"⟩)) (.binop .le (.var ⟨12, "d"⟩) (.binop .sub (.int 0) (.int 2))) (.bool false))) (.letin ⟨4, "%r"⟩ (.binop .div (.int 100) (.var ⟨12, "d"⟩)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨16, "_"⟩ (.app (.var ⟨10, "next"⟩) (.int 3)) (.letin ⟨18, "_"⟩ (.app (.var ⟨14, "ratio"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.int 0) (.int 3)) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.int 0)))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨8, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨12, "d"⟩, { int := (.ofItv (.range (.fin (-3)) (.fin (-3)))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
