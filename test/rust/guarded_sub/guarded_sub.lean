import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨3, "sub"⟩ (.lam ⟨0, "a"⟩ (.lam ⟨1, "b"⟩ (.ite (.binop .lt (.var ⟨0, "a"⟩) (.var ⟨1, "b"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨1, "b"⟩) (.var ⟨0, "a"⟩)) (.letin ⟨2, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 255)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.int 0)))) (.letin ⟨7, "bad_ne"⟩ (.lam ⟨4, "a"⟩ (.lam ⟨5, "b"⟩ (.ite (.binop .ne (.var ⟨4, "a"⟩) (.var ⟨5, "b"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨5, "b"⟩) (.var ⟨4, "a"⟩)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 255)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.int 0)))) (.letin ⟨11, "bad_flip"⟩ (.lam ⟨8, "a"⟩ (.lam ⟨9, "b"⟩ (.ite (.binop .lt (.var ⟨8, "a"⟩) (.var ⟨9, "b"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨8, "a"⟩) (.var ⟨9, "b"⟩)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 255)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.int 0)))) (.letin ⟨18, "sub3"⟩ (.lam ⟨12, "a"⟩ (.lam ⟨13, "b"⟩ (.lam ⟨14, "c"⟩ (.ite (.ite (.ite (.binop .lt (.var ⟨13, "b"⟩) (.int 100)) (.binop .lt (.var ⟨14, "c"⟩) (.int 100)) (.bool false)) (.binop .le (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨13, "b"⟩) (.var ⟨14, "c"⟩)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 255)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨12, "a"⟩)) (.bool false)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨12, "a"⟩) (.var ⟨13, "b"⟩)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 255)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨14, "c"⟩)) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 255)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.int 0))))) (.letin ⟨26, "bad_sub3"⟩ (.lam ⟨19, "a"⟩ (.lam ⟨20, "b"⟩ (.lam ⟨21, "c"⟩ (.ite (.ite (.ite (.ite (.binop .lt (.var ⟨20, "b"⟩) (.int 100)) (.binop .lt (.var ⟨21, "c"⟩) (.int 100)) (.bool false)) (.binop .lt (.var ⟨19, "a"⟩) (.int 255)) (.bool false)) (.binop .le (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨20, "b"⟩) (.var ⟨21, "c"⟩)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 255)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨19, "a"⟩) (.int 1)) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 255)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.bool false)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨19, "a"⟩) (.var ⟨20, "b"⟩)) (.letin ⟨24, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 255)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨21, "c"⟩)) (.letin ⟨25, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 255)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.int 0))))) .unit)))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "a"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨1, "b"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨4, "a"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨5, "b"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨8, "a"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨9, "b"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨12, "a"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨13, "b"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨14, "c"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨19, "a"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨20, "b"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨21, "c"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
