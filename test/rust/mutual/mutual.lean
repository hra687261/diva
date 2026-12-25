import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letand ⟨0, "ping"⟩ ⟨2, "n"⟩ (.letin ⟨-2, "%requires"⟩ (.assert (.binop .ge (.var ⟨2, "n"⟩) (.int 0))) (.ite (.binop .eq (.var ⟨2, "n"⟩) (.int 0)) (.int 0) (.app (.var ⟨1, "pong"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨2, "n"⟩) (.int 1)) (.letin ⟨3, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩)))))) (.letrec ⟨1, "pong"⟩ ⟨5, "n"⟩ (.letin ⟨-2, "%requires"⟩ (.assert (.binop .ge (.var ⟨5, "n"⟩) (.int 0))) (.ite (.binop .eq (.var ⟨5, "n"⟩) (.int 0)) (.int 1) (.app (.var ⟨0, "ping"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨5, "n"⟩) (.int 1)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩)))))) (.letin ⟨8, "_"⟩ (.assert (.binop .le (.app (.var ⟨0, "ping"⟩) (.int 4)) (.int 1))) .unit)))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨2, "n"⟩, { int := ⟨(.range (.fin 0) (.fin 4)), [(3, 3)]⟩, tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨0, "ping"⟩, { int := (.ofItv (.range (.fin 0) (.fin 1))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨5, "n"⟩, { int := ⟨(.range (.fin 0) (.fin 3)), [(2, 2)]⟩, tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨1, "pong"⟩, { int := (.ofItv (.range (.fin 0) (.fin 1))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
