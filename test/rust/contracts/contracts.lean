import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨8, "twice"⟩ (.lam ⟨6, "x"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨6, "x"⟩)) (.binop .le (.var ⟨6, "x"⟩) (.int 1000)) (.bool false))) (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨6, "x"⟩) (.int 2)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨14, "max"⟩ (.lam ⟨10, "a"⟩ (.lam ⟨11, "b"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨10, "a"⟩)) (.binop .le (.var ⟨10, "a"⟩) (.int 100)) (.bool false))) (.letin ⟨1, "%requires"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨11, "b"⟩)) (.binop .le (.var ⟨11, "b"⟩) (.int 100)) (.bool false))) (.letin ⟨13, "%join"⟩ (.lam ⟨12, "_"⟩ (.var ⟨11, "b"⟩)) (.ite (.binop .gt (.var ⟨10, "a"⟩) (.var ⟨11, "b"⟩)) (.var ⟨10, "a"⟩) (.app (.var ⟨13, "%join"⟩) .unit))))))) (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨8, "twice"⟩) (.int 3)) (.app (.app (.var ⟨14, "max"⟩) (.int 1)) (.int 2))) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨6, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨10, "a"⟩, { int := (.ofItv (.range (.fin 1) (.fin 1))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨11, "b"⟩, { int := (.ofItv (.range (.fin 2) (.fin 2))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨12, "_"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := true, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
