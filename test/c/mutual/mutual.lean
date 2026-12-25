import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨2, "dec"⟩ (.lam ⟨0, "n"⟩ (.letin ⟨-2, "%requires"⟩ (.assert (.binop .gt (.var ⟨0, "n"⟩) (.int 0))) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨0, "n"⟩) (.int 1)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letand ⟨4, "even"⟩ ⟨6, "n"⟩ (.letin ⟨-2, "%requires"⟩ (.assert (.binop .ge (.var ⟨6, "n"⟩) (.int 0))) (.ite (.binop .eq (.var ⟨6, "n"⟩) (.int 0)) (.int 1) (.app (.var ⟨5, "odd"⟩) (.app (.var ⟨2, "dec"⟩) (.var ⟨6, "n"⟩))))) (.letrec ⟨5, "odd"⟩ ⟨8, "n"⟩ (.letin ⟨-2, "%requires"⟩ (.assert (.binop .ge (.var ⟨8, "n"⟩) (.int 0))) (.ite (.binop .eq (.var ⟨8, "n"⟩) (.int 0)) (.int 0) (.app (.var ⟨4, "even"⟩) (.app (.var ⟨2, "dec"⟩) (.var ⟨8, "n"⟩))))) (.app (.var ⟨4, "even"⟩) (.int 4)))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "n"⟩, { int := ⟨(.range (.fin 1) (.fin 4)), [(3, 3)]⟩, tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨0, "n"⟩, { int := ⟨(.range (.fin 1) (.fin 3)), [(2, 2)]⟩, tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨6, "n"⟩, { int := ⟨(.range (.fin 0) (.fin 4)), [(3, 3)]⟩, tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨4, "even"⟩, { int := (.ofItv (.range (.fin 0) (.fin 1))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨8, "n"⟩, { int := ⟨(.range (.fin 0) (.fin 3)), [(2, 2)]⟩, tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨5, "odd"⟩, { int := (.ofItv (.range (.fin 0) (.fin 1))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
