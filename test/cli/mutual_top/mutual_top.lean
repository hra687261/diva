import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letand ⟨0, "ping"⟩ ⟨2, "n"⟩ (.letin ⟨-2, "%requires"⟩ (.assert (.binop .ge (.var ⟨2, "n"⟩) (.int 0))) (.ite (.binop .le (.var ⟨2, "n"⟩) (.int 0)) (.int 0) (.binop .add (.int 1) (.app (.var ⟨1, "pong"⟩) (.binop .sub (.var ⟨2, "n"⟩) (.int 1)))))) (.letrec ⟨1, "pong"⟩ ⟨4, "n"⟩ (.letin ⟨-2, "%requires"⟩ (.assert (.binop .ge (.var ⟨4, "n"⟩) (.int 0))) (.ite (.binop .le (.var ⟨4, "n"⟩) (.int 0)) (.int 0) (.binop .add (.int 2) (.app (.var ⟨0, "ping"⟩) (.binop .sub (.var ⟨4, "n"⟩) (.int 1)))))) (.letin ⟨6, "_"⟩ (.assert (.binop .ge (.app (.var ⟨0, "ping"⟩) (.int 4)) (.int 0))) (.var ⟨6, "_"⟩))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨2, "n"⟩, { int := ⟨(.range (.fin 0) (.fin 4)), [(3, 3)]⟩, tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨0, "ping"⟩, { int := ⟨(.range (.fin 0) .posInf), [(2, 2)]⟩, tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨4, "n"⟩, { int := ⟨(.range (.fin 0) (.fin 3)), [(2, 2)]⟩, tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨1, "pong"⟩, { int := ⟨(.range (.fin 0) .posInf), [(1, 1)]⟩, tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
