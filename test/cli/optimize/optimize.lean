import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨6, "width"⟩ (.int 8) (.letin ⟨7, "height"⟩ (.binop .add (.binop .mul (.var ⟨6, "width"⟩) (.int 2)) (.int 4)) (.letin ⟨8, "area"⟩ (.binop .mul (.var ⟨6, "width"⟩) (.var ⟨7, "height"⟩)) (.letin ⟨9, "debug"⟩ (.bool false) (.letin ⟨11, "scale"⟩ (.lam ⟨10, "x"⟩ (.ite (.var ⟨9, "debug"⟩) (.binop .mul (.var ⟨10, "x"⟩) (.int 1000)) (.ite (.binop .lt (.var ⟨10, "x"⟩) (.int 0)) (.int 0) (.binop .add (.binop .mul (.var ⟨10, "x"⟩) (.int 1)) (.int 0))))) (.letin ⟨14, "clamp"⟩ (.lam ⟨12, "x"⟩ (.ite (.binop .lt (.var ⟨12, "x"⟩) (.int 0)) (.int 0) (.ite (.binop .lt (.var ⟨12, "x"⟩) (.int 0)) (.int 1) (.letin ⟨13, "_"⟩ (.assert (.binop .ge (.var ⟨12, "x"⟩) (.int 0))) (.var ⟨12, "x"⟩))))) (.binop .add (.app (.var ⟨11, "scale"⟩) (.var ⟨8, "area"⟩)) (.app (.var ⟨14, "clamp"⟩) (.int 3)))))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨10, "x"⟩, { int := (.ofItv (.range (.fin 160) (.fin 160))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨12, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
