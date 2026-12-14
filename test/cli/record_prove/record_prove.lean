import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨9, "sum"⟩ (.lam ⟨7, "a"⟩ (.letin ⟨8, "p"⟩ (.record [(.var ⟨7, "a"⟩), (.int 2)]) (.binop .add (.field (.var ⟨8, "p"⟩) 0) (.field (.var ⟨8, "p"⟩) 1)))) (.letin ⟨14, "bump"⟩ (.lam ⟨11, "a"⟩ (.letin ⟨12, "q"⟩ (.record [(.var ⟨11, "a"⟩), (.int 1)]) (.letin ⟨13, "q"⟩ (.setField (.var ⟨12, "q"⟩) 0 (.binop .add (.field (.var ⟨12, "q"⟩) 0) (.field (.var ⟨12, "q"⟩) 1))) (.field (.var ⟨13, "q"⟩) 0)))) (.letin ⟨18, "wrong"⟩ (.lam ⟨16, "a"⟩ (.letin ⟨17, "p"⟩ (.record [(.var ⟨16, "a"⟩), (.var ⟨16, "a"⟩)]) (.field (.var ⟨17, "p"⟩) 2))) (.binop .add (.app (.var ⟨9, "sum"⟩) (.int 1)) (.app (.var ⟨14, "bump"⟩) (.int 2))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨7, "a"⟩, { int := (.ofItv (.range (.fin 1) (.fin 1))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨11, "a"⟩, { int := (.ofItv (.range (.fin 2) (.fin 2))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨16, "a"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
