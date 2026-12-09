import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨6, "Base.Consts.one"⟩ (.int 1) (.letin ⟨9, "Mylib.Util.next"⟩ (.lam ⟨7, "x"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨7, "x"⟩)) (.binop .lt (.var ⟨7, "x"⟩) (.int 100)) (.bool false))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨7, "x"⟩) (.var ⟨6, "Base.Consts.one"⟩)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨12, "Mylib.Calc.twice"⟩ (.lam ⟨11, "x"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨11, "x"⟩)) (.binop .lt (.var ⟨11, "x"⟩) (.int 50)) (.bool false))) (.app (.var ⟨9, "Mylib.Util.next"⟩) (.app (.var ⟨9, "Mylib.Util.next"⟩) (.var ⟨11, "x"⟩))))) (.letin ⟨14, "_"⟩ (.app (.var ⟨12, "Mylib.Calc.twice"⟩) (.int 3)) .unit))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨7, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨7, "x"⟩, { int := (.ofItv (.range (.fin 4) (.fin 4))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨11, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
