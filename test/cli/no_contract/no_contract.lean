import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨7, "half"⟩ (.lam ⟨6, "x"⟩ (.binop .div (.var ⟨6, "x"⟩) (.int 2))) (.letin ⟨9, "inv"⟩ (.lam ⟨8, "x"⟩ (.binop .div (.int 100) (.var ⟨8, "x"⟩))) (.letin ⟨11, "unused"⟩ (.lam ⟨10, "x"⟩ (.binop .div (.int 1) (.int 0))) (.letin ⟨13, "f"⟩ (.lam ⟨12, "x"⟩ (.binop .add (.app (.var ⟨7, "half"⟩) (.var ⟨12, "x"⟩)) (.app (.var ⟨9, "inv"⟩) (.var ⟨12, "x"⟩)))) (.app (.var ⟨13, "f"⟩) (.int 3))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨6, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨8, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨10, "x"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨12, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
