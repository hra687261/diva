import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨9, "half"⟩ (.lam ⟨8, "x"⟩ (.binop .div (.var ⟨8, "x"⟩) (.int 2))) (.letin ⟨11, "inv"⟩ (.lam ⟨10, "x"⟩ (.binop .div (.int 100) (.var ⟨10, "x"⟩))) (.letin ⟨13, "unused"⟩ (.lam ⟨12, "x"⟩ (.binop .div (.int 1) (.int 0))) (.letin ⟨15, "f"⟩ (.lam ⟨14, "x"⟩ (.binop .add (.app (.var ⟨9, "half"⟩) (.var ⟨14, "x"⟩)) (.app (.var ⟨11, "inv"⟩) (.var ⟨14, "x"⟩)))) (.app (.var ⟨15, "f"⟩) (.int 3))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨8, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨10, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨12, "x"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨14, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
