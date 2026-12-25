import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨1, "first"⟩ (.lam ⟨0, "a"⟩ (.get (.var ⟨0, "a"⟩) (.int 0))) (.letin ⟨4, "get"⟩ (.lam ⟨2, "a"⟩ (.lam ⟨3, "i"⟩ (.ite (.binop .lt (.var ⟨3, "i"⟩) (.len (.var ⟨2, "a"⟩))) (.get (.var ⟨2, "a"⟩) (.var ⟨3, "i"⟩)) (.int 0)))) (.letin ⟨7, "bad"⟩ (.lam ⟨5, "a"⟩ (.lam ⟨6, "i"⟩ (.get (.var ⟨5, "a"⟩) (.var ⟨6, "i"⟩)))) (.letin ⟨13, "head"⟩ (.lam ⟨8, "s"⟩ (.ite (.binop .eq (.field (.var ⟨8, "s"⟩) 2) (.int 0)) (.int 0) (.letin ⟨9, "%s"⟩ (.var ⟨8, "s"⟩) (.letin ⟨10, "%i"⟩ (.int 0) (.letin ⟨11, "%l"⟩ (.field (.var ⟨9, "%s"⟩) 2) (.letin ⟨12, "_"⟩ (.assert (.binop .lt (.var ⟨10, "%i"⟩) (.var ⟨11, "%l"⟩))) (.get (.field (.var ⟨9, "%s"⟩) 0) (.binop .add (.field (.var ⟨9, "%s"⟩) 1) (.var ⟨10, "%i"⟩))))))))) (.letin ⟨20, "last"⟩ (.lam ⟨14, "v"⟩ (.ite (.binop .eq (.field (.var ⟨14, "v"⟩) 1) (.int 0)) (.int 0) (.letin ⟨15, "%s"⟩ (.var ⟨14, "v"⟩) (.letin ⟨17, "%i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .sub (.field (.var ⟨14, "v"⟩) 1) (.int 1)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 18446744073709551615)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨18, "%l"⟩ (.field (.var ⟨15, "%s"⟩) 1) (.letin ⟨19, "_"⟩ (.assert (.binop .lt (.var ⟨17, "%i"⟩) (.var ⟨18, "%l"⟩))) (.get (.field (.var ⟨15, "%s"⟩) 0) (.var ⟨17, "%i"⟩)))))))) (.letin ⟨26, "peek"⟩ (.lam ⟨21, "b"⟩ (.ite (.binop .eq (.field (.field (.var ⟨21, "b"⟩) 0) 1) (.int 0)) (.int 0) (.letin ⟨22, "%s"⟩ (.field (.var ⟨21, "b"⟩) 0) (.letin ⟨23, "%i"⟩ (.int 0) (.letin ⟨24, "%l"⟩ (.field (.var ⟨22, "%s"⟩) 1) (.letin ⟨25, "_"⟩ (.assert (.binop .lt (.var ⟨23, "%i"⟩) (.var ⟨24, "%l"⟩))) (.get (.field (.var ⟨22, "%s"⟩) 0) (.var ⟨23, "%i"⟩)))))))) (.letin ⟨33, "bad_slice"⟩ (.lam ⟨27, "s"⟩ (.lam ⟨28, "i"⟩ (.letin ⟨29, "%s"⟩ (.var ⟨27, "s"⟩) (.letin ⟨30, "%i"⟩ (.var ⟨28, "i"⟩) (.letin ⟨31, "%l"⟩ (.field (.var ⟨29, "%s"⟩) 2) (.letin ⟨32, "_"⟩ (.assert (.binop .lt (.var ⟨30, "%i"⟩) (.var ⟨31, "%l"⟩))) (.get (.field (.var ⟨29, "%s"⟩) 0) (.binop .add (.field (.var ⟨29, "%s"⟩) 1) (.var ⟨30, "%i"⟩))))))))) (.letin ⟨40, "bad_vec"⟩ (.lam ⟨34, "v"⟩ (.lam ⟨35, "i"⟩ (.letin ⟨36, "%s"⟩ (.var ⟨34, "v"⟩) (.letin ⟨37, "%i"⟩ (.var ⟨35, "i"⟩) (.letin ⟨38, "%l"⟩ (.field (.var ⟨36, "%s"⟩) 1) (.letin ⟨39, "_"⟩ (.assert (.binop .lt (.var ⟨37, "%i"⟩) (.var ⟨38, "%l"⟩))) (.get (.field (.var ⟨36, "%s"⟩) 0) (.var ⟨37, "%i"⟩)))))))) (.letin ⟨42, "rows"⟩ (.lam ⟨41, "v"⟩ (.field (.var ⟨41, "v"⟩) 1)) .unit)))))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "a"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨2, "a"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨3, "i"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨5, "a"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨6, "i"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨8, "s"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨14, "v"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨21, "b"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨27, "s"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨28, "i"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨34, "v"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨35, "i"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨41, "v"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
