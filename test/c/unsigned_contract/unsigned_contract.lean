import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨7, "digit"⟩ (.lam ⟨6, "x"⟩ (.binop .mod (.var ⟨6, "x"⟩) (.int 10))) (.letin ⟨10, "dec"⟩ (.lam ⟨9, "x"⟩ (.binop .mod (.binop .add (.binop .sub (.var ⟨9, "x"⟩) (.int 1)) (.int 4294967296)) (.int 4294967296))) (.letin ⟨12, "%c"⟩ (.app (.var ⟨7, "digit"⟩) (.app (.var ⟨10, "dec"⟩) (.int 0))) (.ite (.binop .le (.var ⟨12, "%c"⟩) (.int 2147483647)) (.var ⟨12, "%c"⟩) (.binop .sub (.var ⟨12, "%c"⟩) (.int 4294967296))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨6, "x"⟩, { int := (.ofItv (.range (.fin 4294967295) (.fin 4294967295))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨9, "x"⟩, { int := (.ofItv (.range (.fin 0) (.fin 0))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
