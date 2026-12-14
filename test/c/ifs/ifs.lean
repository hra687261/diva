import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨18, "clamp"⟩ (.lam ⟨8, "x"⟩ (.lam ⟨9, "lo"⟩ (.lam ⟨10, "hi"⟩ (.letin ⟨11, "r"⟩ (.var ⟨8, "x"⟩) (.letin ⟨16, "r"⟩ (.ite (.binop .lt (.var ⟨8, "x"⟩) (.var ⟨9, "lo"⟩)) (.letin ⟨12, "r"⟩ (.var ⟨9, "lo"⟩) (.var ⟨12, "r"⟩)) (.letin ⟨14, "r"⟩ (.ite (.binop .gt (.var ⟨8, "x"⟩) (.var ⟨10, "hi"⟩)) (.letin ⟨13, "r"⟩ (.var ⟨10, "hi"⟩) (.var ⟨13, "r"⟩)) (.var ⟨11, "r"⟩)) (.letin ⟨15, "r"⟩ (.var ⟨14, "r"⟩) (.var ⟨15, "r"⟩)))) (.letin ⟨17, "r"⟩ (.var ⟨16, "r"⟩) (.var ⟨17, "r"⟩))))))) (.letin ⟨19, "a"⟩ (.int 5) (.letin ⟨20, "b"⟩ (.int 0) (.letin ⟨25, "b"⟩ (.ite (.binop .gt (.var ⟨19, "a"⟩) (.int 3)) (.letin ⟨22, "b"⟩ (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨19, "a"⟩) (.int 2)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨23, "a"⟩ (.int 1) (.var ⟨22, "b"⟩))) (.letin ⟨24, "b"⟩ (.int 7) (.var ⟨24, "b"⟩))) (.letin ⟨30, "a"⟩ (.ite (.binop .gt (.var ⟨19, "a"⟩) (.int 3)) (.letin ⟨27, "b"⟩ (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨19, "a"⟩) (.int 2)) (.letin ⟨26, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨28, "a"⟩ (.int 1) (.var ⟨28, "a"⟩))) (.letin ⟨29, "b"⟩ (.int 7) (.var ⟨19, "a"⟩))) (.letin ⟨31, "b"⟩ (.var ⟨25, "b"⟩) (.letin ⟨32, "a"⟩ (.var ⟨30, "a"⟩) (.ite (.binop .eq (.var ⟨31, "b"⟩) (.int 0)) (.letin ⟨4, "%r"⟩ (.binop .div (.int 1) (.var ⟨31, "b"⟩)) (.letin ⟨33, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨32, "a"⟩) (.int 100)) (.letin ⟨34, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨31, "b"⟩)) (.letin ⟨35, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨8, "x"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨9, "lo"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨10, "hi"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
