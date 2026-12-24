import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨1, "three"⟩ (.lam ⟨0, "x"⟩ (.listLen (.cons (.var ⟨0, "x"⟩) (.cons (.binop .add (.var ⟨0, "x"⟩) (.int 1)) (.cons (.int 0) .nil))))) (.letin ⟨5, "more"⟩ (.lam ⟨3, "x"⟩ (.letin ⟨-2, "%requires"⟩ (.assert (.binop .le (.int 0) (.var ⟨3, "x"⟩))) (.letin ⟨4, "l"⟩ (.cons (.var ⟨3, "x"⟩) (.cons (.var ⟨3, "x"⟩) .nil)) (.binop .add (.listLen (.cons (.int 0) (.var ⟨4, "l"⟩))) (.var ⟨3, "x"⟩))))) (.binop .add (.app (.var ⟨1, "three"⟩) (.int 5)) (.app (.var ⟨5, "more"⟩) (.int 2)))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "x"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨3, "x"⟩, { int := (.ofItv (.range (.fin 2) (.fin 2))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
