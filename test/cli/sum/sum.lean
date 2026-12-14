import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letrec ⟨7, "sum"⟩ ⟨8, "n"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.binop .ge (.var ⟨8, "n"⟩) (.int 0))) (.ite (.binop .le (.var ⟨8, "n"⟩) (.int 0)) (.int 0) (.binop .add (.var ⟨8, "n"⟩) (.app (.var ⟨7, "sum"⟩) (.binop .sub (.var ⟨8, "n"⟩) (.int 1)))))) (.app (.var ⟨7, "sum"⟩) (.int 10)))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨8, "n"⟩, { int := (.ofItv (.range (.fin 0) (.fin 10))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨7, "sum"⟩, { int := (.ofItv (.range (.fin 0) .posInf)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
