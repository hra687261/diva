import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨7, "width"⟩ (.int 8) (.letin ⟨8, "height"⟩ (.binop .add (.binop .mul (.var ⟨7, "width"⟩) (.int 2)) (.int 4)) (.letin ⟨9, "area"⟩ (.binop .mul (.var ⟨7, "width"⟩) (.var ⟨8, "height"⟩)) (.letin ⟨10, "debug"⟩ (.bool false) (.letin ⟨12, "scale"⟩ (.lam ⟨11, "x"⟩ (.ite (.var ⟨10, "debug"⟩) (.binop .mul (.var ⟨11, "x"⟩) (.int 1000)) (.ite (.binop .lt (.var ⟨11, "x"⟩) (.int 0)) (.int 0) (.binop .add (.binop .mul (.var ⟨11, "x"⟩) (.int 1)) (.int 0))))) (.letin ⟨15, "clamp"⟩ (.lam ⟨13, "x"⟩ (.ite (.binop .lt (.var ⟨13, "x"⟩) (.int 0)) (.int 0) (.ite (.binop .lt (.var ⟨13, "x"⟩) (.int 0)) (.int 1) (.letin ⟨14, "_"⟩ (.assert (.binop .ge (.var ⟨13, "x"⟩) (.int 0))) (.var ⟨13, "x"⟩))))) (.binop .add (.app (.var ⟨12, "scale"⟩) (.var ⟨9, "area"⟩)) (.app (.var ⟨15, "clamp"⟩) (.int 3)))))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨11, "x"⟩, { int := (.ofItv (.range (.fin 160) (.fin 160))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨13, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
