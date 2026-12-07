import Diva.AbsInt.ItvUnion
import Diva.Verify.OptSound

/-! Certificate written by `diva opt --cert`. The theorem `optimized_correct` states
that `optimized` is equivalent to `source`. -/

/-- The program. -/
def source : Diva.Expr :=
  (.letin ⟨6, "width"⟩ (.int 8) (.letin ⟨7, "height"⟩ (.binop .add (.binop .mul (.var ⟨6, "width"⟩) (.int 2)) (.int 4)) (.letin ⟨8, "area"⟩ (.binop .mul (.var ⟨6, "width"⟩) (.var ⟨7, "height"⟩)) (.letin ⟨9, "debug"⟩ (.bool false) (.letin ⟨11, "scale"⟩ (.lam ⟨10, "x"⟩ (.ite (.var ⟨9, "debug"⟩) (.binop .mul (.var ⟨10, "x"⟩) (.int 1000)) (.ite (.binop .lt (.var ⟨10, "x"⟩) (.int 0)) (.int 0) (.binop .add (.binop .mul (.var ⟨10, "x"⟩) (.int 1)) (.int 0))))) (.letin ⟨14, "clamp"⟩ (.lam ⟨12, "x"⟩ (.ite (.binop .lt (.var ⟨12, "x"⟩) (.int 0)) (.int 0) (.ite (.binop .lt (.var ⟨12, "x"⟩) (.int 0)) (.int 1) (.letin ⟨13, "_"⟩ (.assert (.binop .ge (.var ⟨12, "x"⟩) (.int 0))) (.var ⟨12, "x"⟩))))) (.binop .add (.app (.var ⟨11, "scale"⟩) (.var ⟨8, "area"⟩)) (.app (.var ⟨14, "clamp"⟩) (.int 3)))))))))

/-- The hints of the analysis. `opt` uses them to choose what to rewrite. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨10, "x"⟩, { int := (.ofItv (.range (.fin 160) (.fin 160))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨12, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The optimised program. -/
def optimized : Diva.Expr :=
  (.letin ⟨11, "scale"⟩ (.lam ⟨10, "x"⟩ (.ite (.binop .lt (.var ⟨10, "x"⟩) (.int 0)) (.int 0) (.var ⟨10, "x"⟩))) (.letin ⟨14, "clamp"⟩ (.lam ⟨12, "x"⟩ (.ite (.binop .lt (.var ⟨12, "x"⟩) (.int 0)) (.int 0) (.var ⟨12, "x"⟩))) (.binop .add (.app (.var ⟨11, "scale"⟩) (.int 160)) (.app (.var ⟨14, "clamp"⟩) (.int 3)))))

/-- `opt`, run by the kernel with the hints, gives `optimized`. -/
theorem opt_source : Diva.Opt.opt hints true ([] : Diva.AbsInt.AEnv Diva.AbsInt.ItvUnion) source = optimized := by
  decide +kernel

/-- The analysis proves that `source` never fails: the kernel runs `mayFail`. -/
theorem source_safe : Diva.AbsInt.mayFail hints ([] : Diva.AbsInt.AEnv Diva.AbsInt.ItvUnion) source = false := by
  decide +kernel

/-- `optimized` is equivalent to `source`: if one of them gives an outcome, the other
    gives a related outcome, with related stores. Related values are equal, except
    closures, whose bodies may be optimised. The checks are erased: `source` never fails. -/
theorem optimized_correct : Diva.Opt.Equiv hints true source optimized :=
  opt_source ▸ Diva.Opt.opt_erase_correct_of_mayFail hints source source_safe
