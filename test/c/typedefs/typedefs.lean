import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨8, "next"⟩ (.lam ⟨6, "a"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.binop .lt (.var ⟨6, "a"⟩) (.int 100))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨6, "a"⟩) (.int 1)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨12, "first"⟩ (.lam ⟨10, "p"⟩ (.letin ⟨11, "x"⟩ (.field (.var ⟨10, "p"⟩) 0) (.var ⟨11, "x"⟩))) (.letin ⟨15, "twice"⟩ (.lam ⟨13, "a"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.ite (.binop .lt (.binop .sub (.int 0) (.int 1000)) (.var ⟨13, "a"⟩)) (.binop .lt (.var ⟨13, "a"⟩) (.int 1000)) (.bool false))) (.letin ⟨4, "%r"⟩ (.binop .mul (.int 2) (.var ⟨13, "a"⟩)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨19, "swapped"⟩ (.lam ⟨17, "p"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.ite (.binop .le (.int 0) (.field (.var ⟨17, "p"⟩) 1)) (.binop .le (.field (.var ⟨17, "p"⟩) 1) (.int 100)) (.bool false))) (.letin ⟨18, "q"⟩ (.record (.cons (.field (.var ⟨17, "p"⟩) 1) (.cons (.int 0) .nil))) (.var ⟨18, "q"⟩)))) (.letin ⟨21, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.int 255) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨23, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨21, "small"⟩) (.int 1)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨24, "t"⟩ (.app (.var ⟨15, "twice"⟩) (.int 4)) (.letin ⟨25, "p"⟩ (.record (.cons (.app (.var ⟨8, "next"⟩) (.var ⟨24, "t"⟩)) (.cons (.int 3) .nil))) (.letin ⟨26, "s"⟩ (.app (.var ⟨19, "swapped"⟩) (.var ⟨25, "p"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨25, "p"⟩) 0) (.field (.var ⟨25, "p"⟩) 1)) (.letin ⟨27, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨26, "s"⟩) 0)) (.letin ⟨28, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))))))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨6, "a"⟩, { int := (.ofItv (.range (.fin 8) (.fin 8))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨10, "p"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨13, "a"⟩, { int := (.ofItv (.range (.fin 4) (.fin 4))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨17, "p"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, record := true, fields := some [{ int := (.ofItv (.range (.fin 9) (.fin 9))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }], len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
