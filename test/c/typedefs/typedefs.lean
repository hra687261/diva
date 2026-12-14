import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨9, "next"⟩ (.lam ⟨7, "a"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.binop .lt (.var ⟨7, "a"⟩) (.int 100))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨7, "a"⟩) (.int 1)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨13, "first"⟩ (.lam ⟨11, "p"⟩ (.letin ⟨12, "x"⟩ (.field (.var ⟨11, "p"⟩) 0) (.var ⟨12, "x"⟩))) (.letin ⟨16, "twice"⟩ (.lam ⟨14, "a"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.ite (.binop .lt (.binop .sub (.int 0) (.int 1000)) (.var ⟨14, "a"⟩)) (.binop .lt (.var ⟨14, "a"⟩) (.int 1000)) (.bool false))) (.letin ⟨4, "%r"⟩ (.binop .mul (.int 2) (.var ⟨14, "a"⟩)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨20, "swapped"⟩ (.lam ⟨18, "p"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.ite (.binop .le (.int 0) (.field (.var ⟨18, "p"⟩) 1)) (.binop .le (.field (.var ⟨18, "p"⟩) 1) (.int 100)) (.bool false))) (.letin ⟨19, "q"⟩ (.record [(.field (.var ⟨18, "p"⟩) 1), (.int 0)]) (.var ⟨19, "q"⟩)))) (.letin ⟨22, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.int 255) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨24, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨22, "small"⟩) (.int 1)) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨25, "t"⟩ (.app (.var ⟨16, "twice"⟩) (.int 4)) (.letin ⟨26, "p"⟩ (.record [(.app (.var ⟨9, "next"⟩) (.var ⟨25, "t"⟩)), (.int 3)]) (.letin ⟨27, "s"⟩ (.app (.var ⟨20, "swapped"⟩) (.var ⟨26, "p"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨26, "p"⟩) 0) (.field (.var ⟨26, "p"⟩) 1)) (.letin ⟨28, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨27, "s"⟩) 0)) (.letin ⟨29, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))))))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨7, "a"⟩, { int := (.ofItv (.range (.fin 8) (.fin 8))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨11, "p"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨14, "a"⟩, { int := (.ofItv (.range (.fin 4) (.fin 4))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨18, "p"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, record := true, fields := some [{ int := (.ofItv (.range (.fin 9) (.fin 9))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }], len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
