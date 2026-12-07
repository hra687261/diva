import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨16, "clamp"⟩ (.lam ⟨6, "x"⟩ (.lam ⟨7, "lo"⟩ (.lam ⟨8, "hi"⟩ (.letin ⟨9, "r"⟩ (.var ⟨6, "x"⟩) (.letin ⟨14, "r"⟩ (.ite (.binop .lt (.var ⟨6, "x"⟩) (.var ⟨7, "lo"⟩)) (.letin ⟨10, "r"⟩ (.var ⟨7, "lo"⟩) (.var ⟨10, "r"⟩)) (.letin ⟨12, "r"⟩ (.ite (.binop .gt (.var ⟨6, "x"⟩) (.var ⟨8, "hi"⟩)) (.letin ⟨11, "r"⟩ (.var ⟨8, "hi"⟩) (.var ⟨11, "r"⟩)) (.var ⟨9, "r"⟩)) (.letin ⟨13, "r"⟩ (.var ⟨12, "r"⟩) (.var ⟨13, "r"⟩)))) (.letin ⟨15, "r"⟩ (.var ⟨14, "r"⟩) (.var ⟨15, "r"⟩))))))) (.letin ⟨17, "a"⟩ (.int 5) (.letin ⟨18, "b"⟩ (.int 0) (.letin ⟨23, "b"⟩ (.ite (.binop .gt (.var ⟨17, "a"⟩) (.int 3)) (.letin ⟨20, "b"⟩ (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨17, "a"⟩) (.int 2)) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨21, "a"⟩ (.int 1) (.var ⟨20, "b"⟩))) (.letin ⟨22, "b"⟩ (.int 7) (.var ⟨22, "b"⟩))) (.letin ⟨28, "a"⟩ (.ite (.binop .gt (.var ⟨17, "a"⟩) (.int 3)) (.letin ⟨25, "b"⟩ (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨17, "a"⟩) (.int 2)) (.letin ⟨24, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨26, "a"⟩ (.int 1) (.var ⟨26, "a"⟩))) (.letin ⟨27, "b"⟩ (.int 7) (.var ⟨17, "a"⟩))) (.letin ⟨29, "b"⟩ (.var ⟨23, "b"⟩) (.letin ⟨30, "a"⟩ (.var ⟨28, "a"⟩) (.ite (.binop .eq (.var ⟨29, "b"⟩) (.int 0)) (.letin ⟨4, "%r"⟩ (.binop .div (.int 1) (.var ⟨29, "b"⟩)) (.letin ⟨31, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨30, "a"⟩) (.int 100)) (.letin ⟨32, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨29, "b"⟩)) (.letin ⟨33, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨6, "x"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨7, "lo"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨8, "hi"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
