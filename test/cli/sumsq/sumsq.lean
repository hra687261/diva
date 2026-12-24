import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letrec ⟨0, "sumsq"⟩ ⟨1, "n"⟩ (.lam ⟨2, "acc"⟩ (.ite (.binop .eq (.var ⟨1, "n"⟩) (.int 0)) (.var ⟨2, "acc"⟩) (.letin ⟨3, "acc"⟩ (.binop .add (.var ⟨2, "acc"⟩) (.binop .mul (.var ⟨1, "n"⟩) (.var ⟨1, "n"⟩))) (.ite (.binop .lt (.var ⟨3, "acc"⟩) (.int 0)) (.int 0) (.app (.app (.var ⟨0, "sumsq"⟩) (.binop .sub (.var ⟨1, "n"⟩) (.int 1))) (.var ⟨3, "acc"⟩)))))) (.app (.app (.var ⟨0, "sumsq"⟩) (.int 10)) (.int 0)))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨1, "n"⟩, { int := (.ofItv (.range (.fin 0) (.fin 10))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨0, "sumsq"⟩, { int := (.ofItv (.range (.fin 0) .posInf)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨2, "acc"⟩, { int := (.ofItv (.range (.fin 0) .posInf)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
