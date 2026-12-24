import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨1, "double"⟩ (.lam ⟨0, "x"⟩ (.binop .add (.var ⟨0, "x"⟩) (.var ⟨0, "x"⟩))) (.letin ⟨3, "quad"⟩ (.lam ⟨2, "x"⟩ (.letin ⟨-2, "%requires"⟩ (.assert (.binop .ge (.var ⟨2, "x"⟩) (.int 0))) (.app (.var ⟨1, "double"⟩) (.app (.var ⟨1, "double"⟩) (.var ⟨2, "x"⟩))))) (.app (.var ⟨3, "quad"⟩) (.int 3))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨0, "x"⟩, { int := (.ofItv (.range (.fin 6) (.fin 6))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨2, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
