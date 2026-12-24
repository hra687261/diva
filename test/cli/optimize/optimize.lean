import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨0, "width"⟩ (.int 8) (.letin ⟨1, "height"⟩ (.binop .add (.binop .mul (.var ⟨0, "width"⟩) (.int 2)) (.int 4)) (.letin ⟨2, "area"⟩ (.binop .mul (.var ⟨0, "width"⟩) (.var ⟨1, "height"⟩)) (.letin ⟨3, "debug"⟩ (.bool false) (.letin ⟨5, "scale"⟩ (.lam ⟨4, "x"⟩ (.ite (.var ⟨3, "debug"⟩) (.binop .mul (.var ⟨4, "x"⟩) (.int 1000)) (.ite (.binop .lt (.var ⟨4, "x"⟩) (.int 0)) (.int 0) (.binop .add (.binop .mul (.var ⟨4, "x"⟩) (.int 1)) (.int 0))))) (.letin ⟨8, "clamp"⟩ (.lam ⟨6, "x"⟩ (.ite (.binop .lt (.var ⟨6, "x"⟩) (.int 0)) (.int 0) (.ite (.binop .lt (.var ⟨6, "x"⟩) (.int 0)) (.int 1) (.letin ⟨7, "_"⟩ (.assert (.binop .ge (.var ⟨6, "x"⟩) (.int 0))) (.var ⟨6, "x"⟩))))) (.binop .add (.app (.var ⟨5, "scale"⟩) (.var ⟨2, "area"⟩)) (.app (.var ⟨8, "clamp"⟩) (.int 3)))))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨4, "x"⟩, { int := (.ofItv (.range (.fin 160) (.fin 160))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨6, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
