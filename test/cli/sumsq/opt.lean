import Diva.AbsInt.ItvUnion
import Diva.Verify.OptSound

/-! Certificate written by `diva opt --cert`. The theorem `optimized_correct` states
that `optimized` is equivalent to `source`. -/

/-- The program. -/
def source : Diva.Expr :=
  (.letrec ⟨8, "sumsq"⟩ ⟨9, "n"⟩ (.lam ⟨10, "acc"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.binop .ge (.var ⟨9, "n"⟩) (.int 0))) (.letin ⟨1, "%requires"⟩ (.assert (.binop .le (.var ⟨9, "n"⟩) (.int 10))) (.letin ⟨1, "%requires"⟩ (.assert (.binop .ge (.var ⟨10, "acc"⟩) (.int 0))) (.ite (.binop .eq (.var ⟨9, "n"⟩) (.int 0)) (.var ⟨10, "acc"⟩) (.letin ⟨11, "acc"⟩ (.binop .add (.var ⟨10, "acc"⟩) (.binop .mul (.var ⟨9, "n"⟩) (.var ⟨9, "n"⟩))) (.ite (.binop .lt (.var ⟨11, "acc"⟩) (.int 0)) (.int 0) (.app (.app (.var ⟨8, "sumsq"⟩) (.binop .sub (.var ⟨9, "n"⟩) (.int 1))) (.var ⟨11, "acc"⟩))))))))) (.app (.app (.var ⟨8, "sumsq"⟩) (.int 10)) (.int 0)))

/-- The hints of the analysis. `opt` uses them to choose what to rewrite. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨9, "n"⟩, { int := (.ofItv (.range (.fin 0) (.fin 10))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨8, "sumsq"⟩, { int := (.ofItv (.range (.fin 0) .posInf)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨10, "acc"⟩, { int := (.ofItv (.range (.fin 0) .posInf)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The optimised program. -/
def optimized : Diva.Expr :=
  (.letrec ⟨8, "sumsq"⟩ ⟨9, "n"⟩ (.lam ⟨10, "acc"⟩ (.ite (.binop .eq (.var ⟨9, "n"⟩) (.int 0)) (.var ⟨10, "acc"⟩) (.letin ⟨11, "acc"⟩ (.binop .add (.var ⟨10, "acc"⟩) (.binop .mul (.var ⟨9, "n"⟩) (.var ⟨9, "n"⟩))) (.app (.app (.var ⟨8, "sumsq"⟩) (.binop .sub (.var ⟨9, "n"⟩) (.int 1))) (.var ⟨11, "acc"⟩))))) (.app (.app (.var ⟨8, "sumsq"⟩) (.int 10)) (.int 0)))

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
