import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨7, "swap"⟩ (.lam ⟨6, "p"⟩ (.record (.cons (.field (.var ⟨6, "p"⟩) 1) (.cons (.field (.var ⟨6, "p"⟩) 0) .nil)))) (.letin ⟨8, "p"⟩ (.record (.cons (.int 1) (.cons (.int 2) .nil))) (.letin ⟨9, "q"⟩ (.setField (.var ⟨8, "p"⟩) 0 (.int 10)) (.letin ⟨10, "nested"⟩ (.record (.cons (.record (.cons (.int 3) (.cons (.int 4) .nil))) (.cons (.int 5) .nil))) (.binop .add (.binop .add (.binop .add (.field (.app (.var ⟨7, "swap"⟩) (.var ⟨9, "q"⟩)) 0) (.binop .mul (.field (.var ⟨9, "q"⟩) 0) (.int 10))) (.field (.var ⟨8, "p"⟩) 0)) (.field (.field (.var ⟨10, "nested"⟩) 0) 1))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨6, "p"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, record := true, fields := some [{ int := (.ofItv (.range (.fin 10) (.fin 10))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }, { int := (.ofItv (.range (.fin 2) (.fin 2))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }], len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
