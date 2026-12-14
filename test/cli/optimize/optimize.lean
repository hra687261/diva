import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨8, "width"⟩ (.int 8) (.letin ⟨9, "height"⟩ (.binop .add (.binop .mul (.var ⟨8, "width"⟩) (.int 2)) (.int 4)) (.letin ⟨10, "area"⟩ (.binop .mul (.var ⟨8, "width"⟩) (.var ⟨9, "height"⟩)) (.letin ⟨11, "debug"⟩ (.bool false) (.letin ⟨13, "scale"⟩ (.lam ⟨12, "x"⟩ (.ite (.var ⟨11, "debug"⟩) (.binop .mul (.var ⟨12, "x"⟩) (.int 1000)) (.ite (.binop .lt (.var ⟨12, "x"⟩) (.int 0)) (.int 0) (.binop .add (.binop .mul (.var ⟨12, "x"⟩) (.int 1)) (.int 0))))) (.letin ⟨16, "clamp"⟩ (.lam ⟨14, "x"⟩ (.ite (.binop .lt (.var ⟨14, "x"⟩) (.int 0)) (.int 0) (.ite (.binop .lt (.var ⟨14, "x"⟩) (.int 0)) (.int 1) (.letin ⟨15, "_"⟩ (.assert (.binop .ge (.var ⟨14, "x"⟩) (.int 0))) (.var ⟨14, "x"⟩))))) (.binop .add (.app (.var ⟨13, "scale"⟩) (.var ⟨10, "area"⟩)) (.app (.var ⟨16, "clamp"⟩) (.int 3)))))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨12, "x"⟩, { int := (.ofItv (.range (.fin 160) (.fin 160))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨14, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
