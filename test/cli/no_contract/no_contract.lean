import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨1, "half"⟩ (.lam ⟨0, "x"⟩ (.binop .div (.var ⟨0, "x"⟩) (.int 2))) (.letin ⟨3, "inv"⟩ (.lam ⟨2, "x"⟩ (.binop .div (.int 100) (.var ⟨2, "x"⟩))) (.letin ⟨5, "unused"⟩ (.lam ⟨4, "x"⟩ (.binop .div (.int 1) (.int 0))) (.letin ⟨7, "f"⟩ (.lam ⟨6, "x"⟩ (.binop .add (.app (.var ⟨1, "half"⟩) (.var ⟨6, "x"⟩)) (.app (.var ⟨3, "inv"⟩) (.var ⟨6, "x"⟩)))) (.app (.var ⟨7, "f"⟩) (.int 3))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨2, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨4, "x"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨6, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
