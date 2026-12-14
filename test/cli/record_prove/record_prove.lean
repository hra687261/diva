import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨10, "sum"⟩ (.lam ⟨8, "a"⟩ (.letin ⟨9, "p"⟩ (.record [(.var ⟨8, "a"⟩), (.int 2)]) (.binop .add (.field (.var ⟨9, "p"⟩) 0) (.field (.var ⟨9, "p"⟩) 1)))) (.letin ⟨15, "bump"⟩ (.lam ⟨12, "a"⟩ (.letin ⟨13, "q"⟩ (.record [(.var ⟨12, "a"⟩), (.int 1)]) (.letin ⟨14, "q"⟩ (.setField (.var ⟨13, "q"⟩) 0 (.binop .add (.field (.var ⟨13, "q"⟩) 0) (.field (.var ⟨13, "q"⟩) 1))) (.field (.var ⟨14, "q"⟩) 0)))) (.letin ⟨19, "wrong"⟩ (.lam ⟨17, "a"⟩ (.letin ⟨18, "p"⟩ (.record [(.var ⟨17, "a"⟩), (.var ⟨17, "a"⟩)]) (.field (.var ⟨18, "p"⟩) 2))) (.binop .add (.app (.var ⟨10, "sum"⟩) (.int 1)) (.app (.var ⟨15, "bump"⟩) (.int 2))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨8, "a"⟩, { int := (.ofItv (.range (.fin 1) (.fin 1))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨12, "a"⟩, { int := (.ofItv (.range (.fin 2) (.fin 2))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨17, "a"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
