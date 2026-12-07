import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letand ⟨6, "ping"⟩ ⟨8, "n"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.binop .ge (.var ⟨8, "n"⟩) (.int 0))) (.ite (.binop .le (.var ⟨8, "n"⟩) (.int 0)) (.int 0) (.binop .add (.int 1) (.app (.var ⟨7, "pong"⟩) (.binop .sub (.var ⟨8, "n"⟩) (.int 1)))))) (.letrec ⟨7, "pong"⟩ ⟨10, "n"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.binop .ge (.var ⟨10, "n"⟩) (.int 0))) (.ite (.binop .le (.var ⟨10, "n"⟩) (.int 0)) (.int 0) (.binop .add (.int 2) (.app (.var ⟨6, "ping"⟩) (.binop .sub (.var ⟨10, "n"⟩) (.int 1)))))) (.letin ⟨12, "_"⟩ (.assert (.binop .ge (.app (.var ⟨6, "ping"⟩) (.int 4)) (.int 0))) (.var ⟨12, "_"⟩))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨8, "n"⟩, { int := (.ofItv (.range (.fin 0) (.fin 4))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨6, "ping"⟩, { int := (.ofItv (.range (.fin 0) .posInf)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨10, "n"⟩, { int := (.ofItv (.range (.fin 0) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨7, "pong"⟩, { int := (.ofItv (.range (.fin 0) .posInf)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
