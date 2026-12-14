import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨17, "clamp"⟩ (.lam ⟨7, "x"⟩ (.lam ⟨8, "lo"⟩ (.lam ⟨9, "hi"⟩ (.letin ⟨10, "r"⟩ (.var ⟨7, "x"⟩) (.letin ⟨15, "r"⟩ (.ite (.binop .lt (.var ⟨7, "x"⟩) (.var ⟨8, "lo"⟩)) (.letin ⟨11, "r"⟩ (.var ⟨8, "lo"⟩) (.var ⟨11, "r"⟩)) (.letin ⟨13, "r"⟩ (.ite (.binop .gt (.var ⟨7, "x"⟩) (.var ⟨9, "hi"⟩)) (.letin ⟨12, "r"⟩ (.var ⟨9, "hi"⟩) (.var ⟨12, "r"⟩)) (.var ⟨10, "r"⟩)) (.letin ⟨14, "r"⟩ (.var ⟨13, "r"⟩) (.var ⟨14, "r"⟩)))) (.letin ⟨16, "r"⟩ (.var ⟨15, "r"⟩) (.var ⟨16, "r"⟩))))))) (.letin ⟨18, "a"⟩ (.int 5) (.letin ⟨19, "b"⟩ (.int 0) (.letin ⟨24, "b"⟩ (.ite (.binop .gt (.var ⟨18, "a"⟩) (.int 3)) (.letin ⟨21, "b"⟩ (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨18, "a"⟩) (.int 2)) (.letin ⟨20, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨22, "a"⟩ (.int 1) (.var ⟨21, "b"⟩))) (.letin ⟨23, "b"⟩ (.int 7) (.var ⟨23, "b"⟩))) (.letin ⟨29, "a"⟩ (.ite (.binop .gt (.var ⟨18, "a"⟩) (.int 3)) (.letin ⟨26, "b"⟩ (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨18, "a"⟩) (.int 2)) (.letin ⟨25, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨27, "a"⟩ (.int 1) (.var ⟨27, "a"⟩))) (.letin ⟨28, "b"⟩ (.int 7) (.var ⟨18, "a"⟩))) (.letin ⟨30, "b"⟩ (.var ⟨24, "b"⟩) (.letin ⟨31, "a"⟩ (.var ⟨29, "a"⟩) (.ite (.binop .eq (.var ⟨30, "b"⟩) (.int 0)) (.letin ⟨4, "%r"⟩ (.binop .div (.int 1) (.var ⟨30, "b"⟩)) (.letin ⟨32, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨31, "a"⟩) (.int 100)) (.letin ⟨33, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨30, "b"⟩)) (.letin ⟨34, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨7, "x"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨8, "lo"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨9, "hi"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
