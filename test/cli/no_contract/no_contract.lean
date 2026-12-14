import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨8, "half"⟩ (.lam ⟨7, "x"⟩ (.binop .div (.var ⟨7, "x"⟩) (.int 2))) (.letin ⟨10, "inv"⟩ (.lam ⟨9, "x"⟩ (.binop .div (.int 100) (.var ⟨9, "x"⟩))) (.letin ⟨12, "unused"⟩ (.lam ⟨11, "x"⟩ (.binop .div (.int 1) (.int 0))) (.letin ⟨14, "f"⟩ (.lam ⟨13, "x"⟩ (.binop .add (.app (.var ⟨8, "half"⟩) (.var ⟨13, "x"⟩)) (.app (.var ⟨10, "inv"⟩) (.var ⟨13, "x"⟩)))) (.app (.var ⟨14, "f"⟩) (.int 3))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨7, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨9, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨11, "x"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨13, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
