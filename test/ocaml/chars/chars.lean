import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨2, "Stdlib.Char.chr"⟩ (.lam ⟨0, "n"⟩ (.ite (.ite (.binop .lt (.var ⟨0, "n"⟩) (.int 0)) (.bool true) (.binop .gt (.var ⟨0, "n"⟩) (.int 255))) (.raise (.ctor ⟨1, "Invalid_argument"⟩ .unit)) (.var ⟨0, "n"⟩))) (.letin ⟨5, "next"⟩ (.lam ⟨3, "c"⟩ (.app (.var ⟨2, "Stdlib.Char.chr"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨3, "c"⟩) (.int 1)) (.letin ⟨4, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨12, "r"⟩ (.letin ⟨6, "%t4"⟩ (.app (.var ⟨2, "Stdlib.Char.chr"⟩) (.int 3)) (.letin ⟨10, "%t3"⟩ (.letin ⟨7, "%t2"⟩ (.int 97) (.letin ⟨8, "%t1"⟩ (.app (.var ⟨5, "next"⟩) (.int 97)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨8, "%t1"⟩) (.var ⟨7, "%t2"⟩)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨10, "%t3"⟩) (.var ⟨6, "%t4"⟩)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.var ⟨12, "r"⟩))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "n"⟩, { int := (.ofItv (.range (.fin 98) (.fin 98))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨0, "n"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨3, "c"⟩, { int := (.ofItv (.range (.fin 97) (.fin 97))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
