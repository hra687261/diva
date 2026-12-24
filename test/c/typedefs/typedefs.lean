import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨2, "next"⟩ (.lam ⟨0, "a"⟩ (.letin ⟨-2, "%requires"⟩ (.assert (.binop .lt (.var ⟨0, "a"⟩) (.int 100))) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "a"⟩) (.int 1)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨6, "first"⟩ (.lam ⟨4, "p"⟩ (.letin ⟨5, "x"⟩ (.field (.var ⟨4, "p"⟩) 0) (.var ⟨5, "x"⟩))) (.letin ⟨9, "twice"⟩ (.lam ⟨7, "a"⟩ (.letin ⟨-2, "%requires"⟩ (.assert (.ite (.binop .lt (.binop .sub (.int 0) (.int 1000)) (.var ⟨7, "a"⟩)) (.binop .lt (.var ⟨7, "a"⟩) (.int 1000)) (.bool false))) (.letin ⟨-5, "%r"⟩ (.binop .mul (.int 2) (.var ⟨7, "a"⟩)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨13, "swapped"⟩ (.lam ⟨11, "p"⟩ (.letin ⟨-2, "%requires"⟩ (.assert (.ite (.binop .le (.int 0) (.field (.var ⟨11, "p"⟩) 1)) (.binop .le (.field (.var ⟨11, "p"⟩) 1) (.int 100)) (.bool false))) (.letin ⟨12, "q"⟩ (.record [(.field (.var ⟨11, "p"⟩) 1), (.int 0)]) (.var ⟨12, "q"⟩)))) (.letin ⟨15, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.int 255) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨17, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨15, "small"⟩) (.int 1)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨18, "t"⟩ (.app (.var ⟨9, "twice"⟩) (.int 4)) (.letin ⟨19, "p"⟩ (.record [(.app (.var ⟨2, "next"⟩) (.var ⟨18, "t"⟩)), (.int 3)]) (.letin ⟨20, "s"⟩ (.app (.var ⟨13, "swapped"⟩) (.var ⟨19, "p"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.field (.var ⟨19, "p"⟩) 0) (.field (.var ⟨19, "p"⟩) 1)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.field (.var ⟨20, "s"⟩) 0)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))))))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "a"⟩, { int := (.ofItv (.range (.fin 8) (.fin 8))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨4, "p"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨7, "a"⟩, { int := (.ofItv (.range (.fin 4) (.fin 4))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨11, "p"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, record := true, fields := some [{ int := (.ofItv (.range (.fin 9) (.fin 9))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }], len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
