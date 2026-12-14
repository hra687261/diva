import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letrec ⟨8, "sumsq"⟩ ⟨9, "n"⟩ (.lam ⟨10, "acc"⟩ (.ite (.binop .eq (.var ⟨9, "n"⟩) (.int 0)) (.var ⟨10, "acc"⟩) (.letin ⟨11, "acc"⟩ (.binop .add (.var ⟨10, "acc"⟩) (.binop .mul (.var ⟨9, "n"⟩) (.var ⟨9, "n"⟩))) (.ite (.binop .lt (.var ⟨11, "acc"⟩) (.int 0)) (.int 0) (.app (.app (.var ⟨8, "sumsq"⟩) (.binop .sub (.var ⟨9, "n"⟩) (.int 1))) (.var ⟨11, "acc"⟩)))))) (.app (.app (.var ⟨8, "sumsq"⟩) (.int 10)) (.int 0)))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨9, "n"⟩, { int := (.ofItv (.range (.fin 0) (.fin 10))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨8, "sumsq"⟩, { int := (.ofItv (.range (.fin 0) .posInf)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨10, "acc"⟩, { int := (.ofItv (.range (.fin 0) .posInf)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
