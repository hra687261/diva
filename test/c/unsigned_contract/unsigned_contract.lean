import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨1, "digit"⟩ (.lam ⟨0, "x"⟩ (.binop .mod (.var ⟨0, "x"⟩) (.int 10))) (.letin ⟨4, "dec"⟩ (.lam ⟨3, "x"⟩ (.binop .mod (.binop .add (.binop .sub (.var ⟨3, "x"⟩) (.int 1)) (.int 4294967296)) (.int 4294967296))) (.letin ⟨6, "%c"⟩ (.app (.var ⟨1, "digit"⟩) (.app (.var ⟨4, "dec"⟩) (.int 0))) (.ite (.binop .le (.var ⟨6, "%c"⟩) (.int 2147483647)) (.var ⟨6, "%c"⟩) (.binop .sub (.var ⟨6, "%c"⟩) (.int 4294967296))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "x"⟩, { int := (.ofItv (.range (.fin 4294967295) (.fin 4294967295))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨3, "x"⟩, { int := (.ofItv (.range (.fin 0) (.fin 0))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
