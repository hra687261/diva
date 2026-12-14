import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨7, "Base.Consts.one"⟩ (.int 1) (.letin ⟨10, "Mylib.Util.next"⟩ (.lam ⟨8, "x"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨8, "x"⟩)) (.binop .lt (.var ⟨8, "x"⟩) (.int 100)) (.bool false))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨8, "x"⟩) (.var ⟨7, "Base.Consts.one"⟩)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨13, "Mylib.Calc.twice"⟩ (.lam ⟨12, "x"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨12, "x"⟩)) (.binop .lt (.var ⟨12, "x"⟩) (.int 50)) (.bool false))) (.app (.var ⟨10, "Mylib.Util.next"⟩) (.app (.var ⟨10, "Mylib.Util.next"⟩) (.var ⟨12, "x"⟩))))) (.letin ⟨15, "_"⟩ (.app (.var ⟨13, "Mylib.Calc.twice"⟩) (.int 3)) .unit))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨8, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨8, "x"⟩, { int := (.ofItv (.range (.fin 4) (.fin 4))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨12, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
