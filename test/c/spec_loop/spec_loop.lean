import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨8, "count"⟩ (.lam ⟨0, "n"⟩ (.letin ⟨-2, "%requires"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨0, "n"⟩)) (.binop .le (.var ⟨0, "n"⟩) (.int 1000)) (.bool false))) (.letin ⟨1, "i"⟩ (.int 0) (.letin ⟨3, "%join"⟩ (.lam ⟨2, "i"⟩ (.var ⟨2, "i"⟩)) (.letrec ⟨4, "%loop"⟩ ⟨5, "i"⟩ (.ite (.binop .lt (.var ⟨5, "i"⟩) (.var ⟨0, "n"⟩)) (.letin ⟨7, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨5, "i"⟩) (.int 1)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨4, "%loop"⟩) (.var ⟨7, "i"⟩))) (.app (.var ⟨3, "%join"⟩) (.var ⟨5, "i"⟩))) (.app (.var ⟨4, "%loop"⟩) (.var ⟨1, "i"⟩))))))) (.app (.var ⟨8, "count"⟩) (.int 5)))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "n"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨2, "i"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨5, "i"⟩, { int := (.ofItv (.range (.fin 0) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨4, "%loop"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
