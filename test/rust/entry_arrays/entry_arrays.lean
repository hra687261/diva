import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨1, "first"⟩ (.lam ⟨0, "a"⟩ (.get (.var ⟨0, "a"⟩) (.int 0))) (.letin ⟨4, "get"⟩ (.lam ⟨2, "a"⟩ (.lam ⟨3, "i"⟩ (.ite (.binop .lt (.var ⟨3, "i"⟩) (.len (.var ⟨2, "a"⟩))) (.get (.var ⟨2, "a"⟩) (.var ⟨3, "i"⟩)) (.int 0)))) (.letin ⟨7, "bad"⟩ (.lam ⟨5, "a"⟩ (.lam ⟨6, "i"⟩ (.get (.var ⟨5, "a"⟩) (.var ⟨6, "i"⟩)))) (.letin ⟨13, "head"⟩ (.lam ⟨8, "s"⟩ (.ite (.binop .eq (.field (.var ⟨8, "s"⟩) 2) (.int 0)) (.int 0) (.letin ⟨9, "%s"⟩ (.var ⟨8, "s"⟩) (.letin ⟨10, "%i"⟩ (.int 0) (.letin ⟨11, "%l"⟩ (.field (.var ⟨9, "%s"⟩) 2) (.letin ⟨12, "_"⟩ (.assert (.binop .lt (.var ⟨10, "%i"⟩) (.var ⟨11, "%l"⟩))) (.get (.field (.var ⟨9, "%s"⟩) 0) (.binop .add (.field (.var ⟨9, "%s"⟩) 1) (.var ⟨10, "%i"⟩))))))))) .unit))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "a"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨2, "a"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨3, "i"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨5, "a"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨6, "i"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨8, "s"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
