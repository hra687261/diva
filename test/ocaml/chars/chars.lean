import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨9, "Stdlib.Char.chr"⟩ (.lam ⟨7, "n"⟩ (.ite (.ite (.binop .lt (.var ⟨7, "n"⟩) (.int 0)) (.bool true) (.binop .gt (.var ⟨7, "n"⟩) (.int 255))) (.raise (.ctor ⟨8, "Invalid_argument"⟩ .unit)) (.var ⟨7, "n"⟩))) (.letin ⟨12, "next"⟩ (.lam ⟨10, "c"⟩ (.app (.var ⟨9, "Stdlib.Char.chr"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨10, "c"⟩) (.int 1)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨19, "r"⟩ (.letin ⟨13, "%t4"⟩ (.app (.var ⟨9, "Stdlib.Char.chr"⟩) (.int 3)) (.letin ⟨17, "%t3"⟩ (.letin ⟨14, "%t2"⟩ (.int 97) (.letin ⟨15, "%t1"⟩ (.app (.var ⟨12, "next"⟩) (.int 97)) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨15, "%t1"⟩) (.var ⟨14, "%t2"⟩)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨17, "%t3"⟩) (.var ⟨13, "%t4"⟩)) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.var ⟨19, "r"⟩))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨7, "n"⟩, { int := (.ofItv (.range (.fin 98) (.fin 98))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨7, "n"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨10, "c"⟩, { int := (.ofItv (.range (.fin 97) (.fin 97))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
