import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨10, "Stdlib.Char.chr"⟩ (.lam ⟨8, "n"⟩ (.ite (.ite (.binop .lt (.var ⟨8, "n"⟩) (.int 0)) (.bool true) (.binop .gt (.var ⟨8, "n"⟩) (.int 255))) (.raise (.ctor ⟨9, "Invalid_argument"⟩ .unit)) (.var ⟨8, "n"⟩))) (.letin ⟨13, "next"⟩ (.lam ⟨11, "c"⟩ (.app (.var ⟨10, "Stdlib.Char.chr"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨11, "c"⟩) (.int 1)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨20, "r"⟩ (.letin ⟨14, "%t4"⟩ (.app (.var ⟨10, "Stdlib.Char.chr"⟩) (.int 3)) (.letin ⟨18, "%t3"⟩ (.letin ⟨15, "%t2"⟩ (.int 97) (.letin ⟨16, "%t1"⟩ (.app (.var ⟨13, "next"⟩) (.int 97)) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨16, "%t1"⟩) (.var ⟨15, "%t2"⟩)) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨18, "%t3"⟩) (.var ⟨14, "%t4"⟩)) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.var ⟨20, "r"⟩))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨8, "n"⟩, { int := (.ofItv (.range (.fin 98) (.fin 98))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨8, "n"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨11, "c"⟩, { int := (.ofItv (.range (.fin 97) (.fin 97))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
