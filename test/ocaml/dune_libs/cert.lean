import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨0, "Base.Consts.one"⟩ (.int 1) (.letin ⟨3, "Mylib.Util.next"⟩ (.lam ⟨1, "x"⟩ (.letin ⟨-2, "%requires"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨1, "x"⟩)) (.binop .lt (.var ⟨1, "x"⟩) (.int 100)) (.bool false))) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨1, "x"⟩) (.var ⟨0, "Base.Consts.one"⟩)) (.letin ⟨2, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨6, "Mylib.Calc.twice"⟩ (.lam ⟨5, "x"⟩ (.letin ⟨-2, "%requires"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨5, "x"⟩)) (.binop .lt (.var ⟨5, "x"⟩) (.int 50)) (.bool false))) (.app (.var ⟨3, "Mylib.Util.next"⟩) (.app (.var ⟨3, "Mylib.Util.next"⟩) (.var ⟨5, "x"⟩))))) (.letin ⟨8, "_"⟩ (.app (.var ⟨6, "Mylib.Calc.twice"⟩) (.int 3)) .unit))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨1, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨1, "x"⟩, { int := (.ofItv (.range (.fin 4) (.fin 4))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨5, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
