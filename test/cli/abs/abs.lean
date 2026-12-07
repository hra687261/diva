import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨7, "abs"⟩ (.lam ⟨6, "x"⟩ (.ite (.binop .lt (.var ⟨6, "x"⟩) (.int 0)) (.binop .sub (.int 0) (.var ⟨6, "x"⟩)) (.var ⟨6, "x"⟩))) (.letin ⟨10, "dist"⟩ (.lam ⟨9, "a"⟩ (.app (.var ⟨7, "abs"⟩) (.binop .sub (.var ⟨9, "a"⟩) (.int 10)))) (.app (.var ⟨10, "dist"⟩) (.int 3))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨6, "x"⟩, { int := (.ofItv (.range (.fin (-7)) (.fin (-7)))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨9, "a"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
