import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨8, "double"⟩ (.lam ⟨7, "x"⟩ (.binop .add (.var ⟨7, "x"⟩) (.var ⟨7, "x"⟩))) (.letin ⟨10, "quad"⟩ (.lam ⟨9, "x"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.binop .ge (.var ⟨9, "x"⟩) (.int 0))) (.app (.var ⟨8, "double"⟩) (.app (.var ⟨8, "double"⟩) (.var ⟨9, "x"⟩))))) (.app (.var ⟨10, "quad"⟩) (.int 3))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨7, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨7, "x"⟩, { int := (.ofItv (.range (.fin 6) (.fin 6))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨9, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
