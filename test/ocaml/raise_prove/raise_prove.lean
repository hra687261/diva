import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨3, "next"⟩ (.lam ⟨0, "x"⟩ (.letin ⟨-2, "%requires"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨0, "x"⟩)) (.binop .lt (.var ⟨0, "x"⟩) (.int 100)) (.bool false))) (.ite (.binop .lt (.var ⟨0, "x"⟩) (.int 0)) (.raise (.ctor ⟨1, "Negative"⟩ .unit)) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "x"⟩) (.int 1)) (.letin ⟨2, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))))) (.letin ⟨9, "guarded"⟩ (.lam ⟨5, "x"⟩ (.letin ⟨-2, "%requires"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨5, "x"⟩)) (.binop .lt (.var ⟨5, "x"⟩) (.int 100)) (.bool false))) (.tryw (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨5, "x"⟩) (.int 1)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))) ⟨7, "%exn"⟩ (.ctorCase (.var ⟨7, "%exn"⟩) ⟨1, "Negative"⟩ ⟨8, "_"⟩ (.int 0) (.raise (.var ⟨7, "%exn"⟩)))))) (.letin ⟨13, "wrong"⟩ (.lam ⟨11, "x"⟩ (.letin ⟨-2, "%requires"⟩ (.assert (.binop .lt (.var ⟨11, "x"⟩) (.int 100))) (.ite (.binop .lt (.var ⟨11, "x"⟩) (.int 0)) (.raise (.ctor ⟨12, "Failure"⟩ .unit)) (.var ⟨11, "x"⟩)))) (.var ⟨13, "wrong"⟩))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "x"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨5, "x"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨11, "x"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
