import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨1, "swap"⟩ (.lam ⟨0, "p"⟩ (.record [(.field (.var ⟨0, "p"⟩) 1), (.field (.var ⟨0, "p"⟩) 0)])) (.letin ⟨2, "p"⟩ (.record [(.int 1), (.int 2)]) (.letin ⟨3, "q"⟩ (.setField (.var ⟨2, "p"⟩) 0 (.int 10)) (.letin ⟨4, "nested"⟩ (.record [(.record [(.int 3), (.int 4)]), (.int 5)]) (.binop .add (.binop .add (.binop .add (.field (.app (.var ⟨1, "swap"⟩) (.var ⟨3, "q"⟩)) 0) (.binop .mul (.field (.var ⟨3, "q"⟩) 0) (.int 10))) (.field (.var ⟨2, "p"⟩) 0)) (.field (.field (.var ⟨4, "nested"⟩) 0) 1))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "p"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, record := true, fields := some [{ int := (.ofItv (.range (.fin 10) (.fin 10))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }, { int := (.ofItv (.range (.fin 2) (.fin 2))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }], len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
