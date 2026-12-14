import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letand ⟨7, "ping"⟩ ⟨9, "n"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.binop .ge (.var ⟨9, "n"⟩) (.int 0))) (.ite (.binop .le (.var ⟨9, "n"⟩) (.int 0)) (.int 0) (.binop .add (.int 1) (.app (.var ⟨8, "pong"⟩) (.binop .sub (.var ⟨9, "n"⟩) (.int 1)))))) (.letrec ⟨8, "pong"⟩ ⟨11, "n"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.binop .ge (.var ⟨11, "n"⟩) (.int 0))) (.ite (.binop .le (.var ⟨11, "n"⟩) (.int 0)) (.int 0) (.binop .add (.int 2) (.app (.var ⟨7, "ping"⟩) (.binop .sub (.var ⟨11, "n"⟩) (.int 1)))))) (.letin ⟨13, "_"⟩ (.assert (.binop .ge (.app (.var ⟨7, "ping"⟩) (.int 4)) (.int 0))) (.var ⟨13, "_"⟩))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨9, "n"⟩, { int := (.ofItv (.range (.fin 0) (.fin 4))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨7, "ping"⟩, { int := (.ofItv (.range (.fin 0) .posInf)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨11, "n"⟩, { int := (.ofItv (.range (.fin 0) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨8, "pong"⟩, { int := (.ofItv (.range (.fin 0) .posInf)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
