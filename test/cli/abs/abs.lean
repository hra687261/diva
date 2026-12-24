import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨1, "abs"⟩ (.lam ⟨0, "x"⟩ (.ite (.binop .lt (.var ⟨0, "x"⟩) (.int 0)) (.binop .sub (.int 0) (.var ⟨0, "x"⟩)) (.var ⟨0, "x"⟩))) (.letin ⟨4, "dist"⟩ (.lam ⟨3, "a"⟩ (.app (.var ⟨1, "abs"⟩) (.binop .sub (.var ⟨3, "a"⟩) (.int 10)))) (.app (.var ⟨4, "dist"⟩) (.int 3))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "x"⟩, { int := (.ofItv (.range (.fin (-7)) (.fin (-7)))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨3, "a"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
