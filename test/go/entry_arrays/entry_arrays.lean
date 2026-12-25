import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨1, "first"⟩ (.lam ⟨0, "a"⟩ (.get (.var ⟨0, "a"⟩) (.int 0))) (.letin ⟨4, "get"⟩ (.lam ⟨2, "a"⟩ (.lam ⟨3, "i"⟩ (.ite (.ite (.binop .le (.int 0) (.var ⟨3, "i"⟩)) (.binop .lt (.var ⟨3, "i"⟩) (.int 4)) (.bool false)) (.get (.var ⟨2, "a"⟩) (.var ⟨3, "i"⟩)) (.int 0)))) (.letin ⟨10, "head"⟩ (.lam ⟨5, "s"⟩ (.ite (.binop .eq (.field (.var ⟨5, "s"⟩) 2) (.int 0)) (.int 0) (.letin ⟨6, "%s"⟩ (.var ⟨5, "s"⟩) (.letin ⟨7, "%i"⟩ (.int 0) (.letin ⟨8, "%l"⟩ (.field (.var ⟨6, "%s"⟩) 2) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨7, "%i"⟩)) (.binop .lt (.var ⟨7, "%i"⟩) (.var ⟨8, "%l"⟩)) (.bool false))) (.get (.field (.var ⟨6, "%s"⟩) 0) (.binop .add (.field (.var ⟨6, "%s"⟩) 1) (.var ⟨7, "%i"⟩))))))))) (.letin ⟨17, "badSlice"⟩ (.lam ⟨11, "s"⟩ (.lam ⟨12, "i"⟩ (.letin ⟨13, "%s"⟩ (.var ⟨11, "s"⟩) (.letin ⟨14, "%i"⟩ (.var ⟨12, "i"⟩) (.letin ⟨15, "%l"⟩ (.field (.var ⟨13, "%s"⟩) 2) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨14, "%i"⟩)) (.binop .lt (.var ⟨14, "%i"⟩) (.var ⟨15, "%l"⟩)) (.bool false))) (.get (.field (.var ⟨13, "%s"⟩) 0) (.binop .add (.field (.var ⟨13, "%s"⟩) 1) (.var ⟨14, "%i"⟩))))))))) .unit))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "a"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨2, "a"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨3, "i"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨5, "s"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨11, "s"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨12, "i"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
