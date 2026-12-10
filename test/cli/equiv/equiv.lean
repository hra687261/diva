import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨9, "clamp"⟩ (.lam ⟨6, "x"⟩ (.lam ⟨7, "lo"⟩ (.lam ⟨8, "hi"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.binop .le (.var ⟨7, "lo"⟩) (.var ⟨8, "hi"⟩))) (.ite (.binop .lt (.var ⟨6, "x"⟩) (.var ⟨7, "lo"⟩)) (.var ⟨7, "lo"⟩) (.ite (.binop .gt (.var ⟨6, "x"⟩) (.var ⟨8, "hi"⟩)) (.var ⟨8, "hi"⟩) (.var ⟨6, "x"⟩))))))) (.letin ⟨12, "twice"⟩ (.lam ⟨11, "x"⟩ (.binop .add (.var ⟨11, "x"⟩) (.var ⟨11, "x"⟩))) (.app (.app (.app (.var ⟨9, "clamp"⟩) (.int 5)) (.int 0)) (.int 10))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨6, "x"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨7, "lo"⟩, { int := (.ofItv (.range (.fin 0) (.fin 0))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨8, "hi"⟩, { int := (.ofItv (.range (.fin 10) (.fin 10))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨11, "x"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
