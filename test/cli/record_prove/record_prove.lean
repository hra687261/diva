import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨8, "sum"⟩ (.lam ⟨6, "a"⟩ (.letin ⟨7, "p"⟩ (.record (.cons (.var ⟨6, "a"⟩) (.cons (.int 2) .nil))) (.binop .add (.field (.var ⟨7, "p"⟩) 0) (.field (.var ⟨7, "p"⟩) 1)))) (.letin ⟨13, "bump"⟩ (.lam ⟨10, "a"⟩ (.letin ⟨11, "q"⟩ (.record (.cons (.var ⟨10, "a"⟩) (.cons (.int 1) .nil))) (.letin ⟨12, "q"⟩ (.setField (.var ⟨11, "q"⟩) 0 (.binop .add (.field (.var ⟨11, "q"⟩) 0) (.field (.var ⟨11, "q"⟩) 1))) (.field (.var ⟨12, "q"⟩) 0)))) (.letin ⟨17, "wrong"⟩ (.lam ⟨15, "a"⟩ (.letin ⟨16, "p"⟩ (.record (.cons (.var ⟨15, "a"⟩) (.cons (.var ⟨15, "a"⟩) .nil))) (.field (.var ⟨16, "p"⟩) 2))) (.binop .add (.app (.var ⟨8, "sum"⟩) (.int 1)) (.app (.var ⟨13, "bump"⟩) (.int 2))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨6, "a"⟩, { int := (.ofItv (.range (.fin 1) (.fin 1))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨10, "a"⟩, { int := (.ofItv (.range (.fin 2) (.fin 2))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨15, "a"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
