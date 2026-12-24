import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨2, "math::square"⟩ (.lam ⟨0, "x"⟩ (.letin ⟨-5, "%r"⟩ (.binop .mul (.var ⟨0, "x"⟩) (.var ⟨0, "x"⟩)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letin ⟨5, "math::helper"⟩ (.lam ⟨3, "x"⟩ (.ite (.binop .lt (.var ⟨3, "x"⟩) (.int 0)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.int 0) (.int 1)) (.letin ⟨4, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.int 1))) (.letin ⟨9, "math::small_square"⟩ (.lam ⟨6, "x"⟩ (.letin ⟨7, "y"⟩ (.app (.var ⟨5, "math::helper"⟩) (.var ⟨6, "x"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .mul (.var ⟨7, "y"⟩) (.var ⟨7, "y"⟩)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨13, "private::div"⟩ (.lam ⟨10, "a"⟩ (.lam ⟨11, "b"⟩ (.letin ⟨-5, "%r"⟩ (.binop .div (.var ⟨10, "a"⟩) (.var ⟨11, "b"⟩)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨16, "safe_div"⟩ (.lam ⟨14, "a"⟩ (.lam ⟨15, "b"⟩ (.ite (.binop .le (.var ⟨15, "b"⟩) (.int 0)) (.int 0) (.app (.app (.var ⟨13, "private::div"⟩) (.var ⟨14, "a"⟩)) (.var ⟨15, "b"⟩))))) (.var ⟨16, "safe_div"⟩))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "x"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨3, "x"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨6, "x"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨10, "a"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨11, "b"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨14, "a"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨15, "b"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
