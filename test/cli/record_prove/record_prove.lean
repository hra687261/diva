import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨2, "sum"⟩ (.lam ⟨0, "a"⟩ (.letin ⟨1, "p"⟩ (.record [(.var ⟨0, "a"⟩), (.int 2)]) (.binop .add (.field (.var ⟨1, "p"⟩) 0) (.field (.var ⟨1, "p"⟩) 1)))) (.letin ⟨7, "bump"⟩ (.lam ⟨4, "a"⟩ (.letin ⟨5, "q"⟩ (.record [(.var ⟨4, "a"⟩), (.int 1)]) (.letin ⟨6, "q"⟩ (.setField (.var ⟨5, "q"⟩) 0 (.binop .add (.field (.var ⟨5, "q"⟩) 0) (.field (.var ⟨5, "q"⟩) 1))) (.field (.var ⟨6, "q"⟩) 0)))) (.letin ⟨11, "wrong"⟩ (.lam ⟨9, "a"⟩ (.letin ⟨10, "p"⟩ (.record [(.var ⟨9, "a"⟩), (.var ⟨9, "a"⟩)]) (.field (.var ⟨10, "p"⟩) 2))) (.binop .add (.app (.var ⟨2, "sum"⟩) (.int 1)) (.app (.var ⟨7, "bump"⟩) (.int 2))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "a"⟩, { int := (.ofItv (.range (.fin 1) (.fin 1))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨4, "a"⟩, { int := (.ofItv (.range (.fin 2) (.fin 2))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨9, "a"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
