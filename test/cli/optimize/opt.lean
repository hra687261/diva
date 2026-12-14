import Diva.AbsInt.ItvUnion
import Diva.Verify.OptSound

/-! Certificate written by `diva opt --cert`. The theorem `optimized_correct` states
that `optimized` is equivalent to `source`. -/

/-- The program. -/
def source : Diva.Expr :=
  (.letin ⟨8, "width"⟩ (.int 8) (.letin ⟨9, "height"⟩ (.binop .add (.binop .mul (.var ⟨8, "width"⟩) (.int 2)) (.int 4)) (.letin ⟨10, "area"⟩ (.binop .mul (.var ⟨8, "width"⟩) (.var ⟨9, "height"⟩)) (.letin ⟨11, "debug"⟩ (.bool false) (.letin ⟨13, "scale"⟩ (.lam ⟨12, "x"⟩ (.ite (.var ⟨11, "debug"⟩) (.binop .mul (.var ⟨12, "x"⟩) (.int 1000)) (.ite (.binop .lt (.var ⟨12, "x"⟩) (.int 0)) (.int 0) (.binop .add (.binop .mul (.var ⟨12, "x"⟩) (.int 1)) (.int 0))))) (.letin ⟨16, "clamp"⟩ (.lam ⟨14, "x"⟩ (.ite (.binop .lt (.var ⟨14, "x"⟩) (.int 0)) (.int 0) (.ite (.binop .lt (.var ⟨14, "x"⟩) (.int 0)) (.int 1) (.letin ⟨15, "_"⟩ (.assert (.binop .ge (.var ⟨14, "x"⟩) (.int 0))) (.var ⟨14, "x"⟩))))) (.binop .add (.app (.var ⟨13, "scale"⟩) (.var ⟨10, "area"⟩)) (.app (.var ⟨16, "clamp"⟩) (.int 3)))))))))

/-- The hints of the analysis. `opt` uses them to choose what to rewrite. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨12, "x"⟩, { int := (.ofItv (.range (.fin 160) (.fin 160))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨14, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The optimised program. -/
def optimized : Diva.Expr :=
  (.letin ⟨13, "scale"⟩ (.lam ⟨12, "x"⟩ (.ite (.binop .lt (.var ⟨12, "x"⟩) (.int 0)) (.int 0) (.var ⟨12, "x"⟩))) (.letin ⟨16, "clamp"⟩ (.lam ⟨14, "x"⟩ (.ite (.binop .lt (.var ⟨14, "x"⟩) (.int 0)) (.int 0) (.var ⟨14, "x"⟩))) (.binop .add (.app (.var ⟨13, "scale"⟩) (.int 160)) (.app (.var ⟨16, "clamp"⟩) (.int 3)))))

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
