import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨9, "f"⟩ (.lam ⟨0, "x"⟩ (.letin ⟨1, "a0"⟩ (.ite (.binop .lt (.var ⟨0, "x"⟩) (.int 0)) (.binop .sub (.int 0) (.var ⟨0, "x"⟩)) (.var ⟨0, "x"⟩)) (.letin ⟨2, "a1"⟩ (.ite (.binop .lt (.var ⟨1, "a0"⟩) (.int 10)) (.binop .add (.var ⟨1, "a0"⟩) (.int 1)) (.var ⟨1, "a0"⟩)) (.letin ⟨3, "a2"⟩ (.ite (.binop .lt (.var ⟨2, "a1"⟩) (.int 20)) (.binop .add (.var ⟨2, "a1"⟩) (.int 1)) (.var ⟨2, "a1"⟩)) (.letin ⟨4, "a3"⟩ (.ite (.binop .lt (.var ⟨3, "a2"⟩) (.int 30)) (.binop .add (.var ⟨3, "a2"⟩) (.int 1)) (.var ⟨3, "a2"⟩)) (.letin ⟨5, "a4"⟩ (.ite (.binop .lt (.var ⟨4, "a3"⟩) (.int 40)) (.binop .add (.var ⟨4, "a3"⟩) (.int 1)) (.var ⟨4, "a3"⟩)) (.letin ⟨6, "a5"⟩ (.ite (.binop .lt (.var ⟨5, "a4"⟩) (.int 50)) (.binop .add (.var ⟨5, "a4"⟩) (.int 1)) (.var ⟨5, "a4"⟩)) (.letin ⟨7, "a6"⟩ (.ite (.binop .lt (.var ⟨6, "a5"⟩) (.int 60)) (.binop .add (.var ⟨6, "a5"⟩) (.int 1)) (.var ⟨6, "a5"⟩)) (.letin ⟨8, "a7"⟩ (.ite (.binop .lt (.var ⟨7, "a6"⟩) (.int 70)) (.binop .add (.var ⟨7, "a6"⟩) (.int 1)) (.var ⟨7, "a6"⟩)) (.var ⟨8, "a7"⟩)))))))))) (.app (.var ⟨9, "f"⟩) (.int 5)))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "x"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
