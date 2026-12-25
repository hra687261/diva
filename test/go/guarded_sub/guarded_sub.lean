import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨3, "sub8"⟩ (.lam ⟨0, "a"⟩ (.lam ⟨1, "b"⟩ (.ite (.binop .lt (.var ⟨0, "a"⟩) (.var ⟨1, "b"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨1, "b"⟩) (.var ⟨0, "a"⟩)) (.letin ⟨2, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 255)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.int 0)))) (.letin ⟨7, "sub64"⟩ (.lam ⟨4, "a"⟩ (.lam ⟨5, "b"⟩ (.ite (.binop .lt (.var ⟨4, "a"⟩) (.var ⟨5, "b"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨5, "b"⟩) (.var ⟨4, "a"⟩)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 18446744073709551615)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.int 0)))) (.letin ⟨11, "badNe"⟩ (.lam ⟨8, "a"⟩ (.lam ⟨9, "b"⟩ (.ite (.binop .ne (.var ⟨8, "a"⟩) (.var ⟨9, "b"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨9, "b"⟩) (.var ⟨8, "a"⟩)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 255)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.int 0)))) (.letin ⟨15, "badFlip"⟩ (.lam ⟨12, "a"⟩ (.lam ⟨13, "b"⟩ (.ite (.binop .lt (.var ⟨12, "a"⟩) (.var ⟨13, "b"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨12, "a"⟩) (.var ⟨13, "b"⟩)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 18446744073709551615)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.int 0)))) .unit))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "a"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨1, "b"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨4, "a"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨5, "b"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨8, "a"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨9, "b"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨12, "a"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨13, "b"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
