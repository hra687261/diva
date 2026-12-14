import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨10, "next"⟩ (.lam ⟨8, "a"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.binop .lt (.var ⟨8, "a"⟩) (.int 100))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨8, "a"⟩) (.int 1)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨14, "first"⟩ (.lam ⟨12, "p"⟩ (.letin ⟨13, "x"⟩ (.field (.var ⟨12, "p"⟩) 0) (.var ⟨13, "x"⟩))) (.letin ⟨17, "twice"⟩ (.lam ⟨15, "a"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.ite (.binop .lt (.binop .sub (.int 0) (.int 1000)) (.var ⟨15, "a"⟩)) (.binop .lt (.var ⟨15, "a"⟩) (.int 1000)) (.bool false))) (.letin ⟨4, "%r"⟩ (.binop .mul (.int 2) (.var ⟨15, "a"⟩)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨21, "swapped"⟩ (.lam ⟨19, "p"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.ite (.binop .le (.int 0) (.field (.var ⟨19, "p"⟩) 1)) (.binop .le (.field (.var ⟨19, "p"⟩) 1) (.int 100)) (.bool false))) (.letin ⟨20, "q"⟩ (.record [(.field (.var ⟨19, "p"⟩) 1), (.int 0)]) (.var ⟨20, "q"⟩)))) (.letin ⟨23, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.int 255) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨25, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨23, "small"⟩) (.int 1)) (.letin ⟨24, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨26, "t"⟩ (.app (.var ⟨17, "twice"⟩) (.int 4)) (.letin ⟨27, "p"⟩ (.record [(.app (.var ⟨10, "next"⟩) (.var ⟨26, "t"⟩)), (.int 3)]) (.letin ⟨28, "s"⟩ (.app (.var ⟨21, "swapped"⟩) (.var ⟨27, "p"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨27, "p"⟩) 0) (.field (.var ⟨27, "p"⟩) 1)) (.letin ⟨29, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨28, "s"⟩) 0)) (.letin ⟨30, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))))))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨8, "a"⟩, { int := (.ofItv (.range (.fin 8) (.fin 8))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨12, "p"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨15, "a"⟩, { int := (.ofItv (.range (.fin 4) (.fin 4))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨19, "p"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, record := true, fields := some [{ int := (.ofItv (.range (.fin 9) (.fin 9))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }], len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
