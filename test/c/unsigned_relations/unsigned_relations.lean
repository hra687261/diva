import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨3, "f"⟩ (.lam ⟨0, "y"⟩ (.letin ⟨1, "x"⟩ (.binop .mod (.binop .add (.binop .add (.var ⟨0, "y"⟩) (.binop .mod (.binop .add (.int 1) (.int 4294967296)) (.int 4294967296))) (.int 4294967296)) (.int 4294967296)) (.letin ⟨2, "_"⟩ (.assert (.binop .gt (.var ⟨1, "x"⟩) (.var ⟨0, "y"⟩))) (.int 0)))) (.app (.var ⟨3, "f"⟩) (.binop .mod (.binop .add (.int 3) (.int 4294967296)) (.int 4294967296))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "y"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
