import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨9, "digit"⟩ (.lam ⟨8, "x"⟩ (.binop .mod (.var ⟨8, "x"⟩) (.int 10))) (.letin ⟨12, "dec"⟩ (.lam ⟨11, "x"⟩ (.binop .mod (.binop .add (.binop .sub (.var ⟨11, "x"⟩) (.int 1)) (.int 4294967296)) (.int 4294967296))) (.letin ⟨14, "%c"⟩ (.app (.var ⟨9, "digit"⟩) (.app (.var ⟨12, "dec"⟩) (.int 0))) (.ite (.binop .le (.var ⟨14, "%c"⟩) (.int 2147483647)) (.var ⟨14, "%c"⟩) (.binop .sub (.var ⟨14, "%c"⟩) (.int 4294967296))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨8, "x"⟩, { int := (.ofItv (.range (.fin 4294967295) (.fin 4294967295))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨11, "x"⟩, { int := (.ofItv (.range (.fin 0) (.fin 0))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
