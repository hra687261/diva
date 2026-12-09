import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨8, "inc"⟩ (.lam ⟨6, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨6, "x"⟩) (.int 1)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letin ⟨11, "double"⟩ (.lam ⟨9, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨9, "x"⟩) (.var ⟨9, "x"⟩)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letin ⟨13, "quad"⟩ (.lam ⟨12, "x"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨12, "x"⟩)) (.binop .le (.var ⟨12, "x"⟩) (.int 1000)) (.bool false))) (.app (.var ⟨11, "double"⟩) (.app (.var ⟨11, "double"⟩) (.app (.var ⟨8, "inc"⟩) (.var ⟨12, "x"⟩)))))) (.letin ⟨15, "_"⟩ (.app (.var ⟨13, "quad"⟩) (.int 3)) .unit))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨6, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨9, "x"⟩, { int := (.ofItv (.range (.fin 4) (.fin 4))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨9, "x"⟩, { int := (.ofItv (.range (.fin 8) (.fin 8))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨12, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
