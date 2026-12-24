import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨8, "clamp"⟩ (.lam ⟨0, "x"⟩ (.lam ⟨1, "lo"⟩ (.lam ⟨2, "hi"⟩ (.letin ⟨3, "r"⟩ (.var ⟨0, "x"⟩) (.letin ⟨7, "r"⟩ (.ite (.binop .lt (.var ⟨0, "x"⟩) (.var ⟨1, "lo"⟩)) (.letin ⟨4, "r"⟩ (.var ⟨1, "lo"⟩) (.var ⟨4, "r"⟩)) (.letin ⟨6, "r"⟩ (.ite (.binop .gt (.var ⟨0, "x"⟩) (.var ⟨2, "hi"⟩)) (.letin ⟨5, "r"⟩ (.var ⟨2, "hi"⟩) (.var ⟨5, "r"⟩)) (.var ⟨3, "r"⟩)) (.var ⟨6, "r"⟩))) (.var ⟨7, "r"⟩)))))) (.letin ⟨9, "a"⟩ (.int 5) (.letin ⟨10, "b"⟩ (.int 0) (.letin ⟨15, "b"⟩ (.ite (.binop .gt (.var ⟨9, "a"⟩) (.int 3)) (.letin ⟨12, "b"⟩ (.letin ⟨-5, "%r"⟩ (.binop .mul (.var ⟨9, "a"⟩) (.int 2)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨13, "a"⟩ (.int 1) (.var ⟨12, "b"⟩))) (.letin ⟨14, "b"⟩ (.int 7) (.var ⟨14, "b"⟩))) (.letin ⟨20, "a"⟩ (.ite (.binop .gt (.var ⟨9, "a"⟩) (.int 3)) (.letin ⟨17, "b"⟩ (.letin ⟨-5, "%r"⟩ (.binop .mul (.var ⟨9, "a"⟩) (.int 2)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨18, "a"⟩ (.int 1) (.var ⟨18, "a"⟩))) (.letin ⟨19, "b"⟩ (.int 7) (.var ⟨9, "a"⟩))) (.letin ⟨21, "b"⟩ (.var ⟨15, "b"⟩) (.ite (.binop .eq (.var ⟨21, "b"⟩) (.int 0)) (.letin ⟨-5, "%r"⟩ (.binop .div (.int 1) (.var ⟨21, "b"⟩)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .mul (.var ⟨20, "a"⟩) (.int 100)) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨21, "b"⟩)) (.letin ⟨24, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "x"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨1, "lo"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨2, "hi"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
