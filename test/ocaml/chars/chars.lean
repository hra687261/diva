import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨8, "Stdlib.Char.chr"⟩ (.lam ⟨6, "n"⟩ (.ite (.ite (.binop .lt (.var ⟨6, "n"⟩) (.int 0)) (.bool true) (.binop .gt (.var ⟨6, "n"⟩) (.int 255))) (.raise (.ctor ⟨7, "Invalid_argument"⟩ .unit)) (.var ⟨6, "n"⟩))) (.letin ⟨11, "next"⟩ (.lam ⟨9, "c"⟩ (.app (.var ⟨8, "Stdlib.Char.chr"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨9, "c"⟩) (.int 1)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨18, "r"⟩ (.letin ⟨12, "%t4"⟩ (.app (.var ⟨8, "Stdlib.Char.chr"⟩) (.int 3)) (.letin ⟨16, "%t3"⟩ (.letin ⟨13, "%t2"⟩ (.int 97) (.letin ⟨14, "%t1"⟩ (.app (.var ⟨11, "next"⟩) (.int 97)) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨14, "%t1"⟩) (.var ⟨13, "%t2"⟩)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨16, "%t3"⟩) (.var ⟨12, "%t4"⟩)) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.var ⟨18, "r"⟩))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨6, "n"⟩, { int := (.ofItv (.range (.fin 98) (.fin 98))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨6, "n"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨9, "c"⟩, { int := (.ofItv (.range (.fin 97) (.fin 97))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
