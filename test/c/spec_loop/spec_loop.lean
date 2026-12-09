import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨14, "count"⟩ (.lam ⟨6, "n"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨6, "n"⟩)) (.binop .le (.var ⟨6, "n"⟩) (.int 1000)) (.bool false))) (.letin ⟨7, "i"⟩ (.int 0) (.letin ⟨9, "%join"⟩ (.lam ⟨8, "i"⟩ (.var ⟨8, "i"⟩)) (.letrec ⟨10, "%loop"⟩ ⟨11, "i"⟩ (.ite (.binop .lt (.var ⟨11, "i"⟩) (.var ⟨6, "n"⟩)) (.letin ⟨13, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨11, "i"⟩) (.int 1)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨10, "%loop"⟩) (.var ⟨13, "i"⟩))) (.app (.var ⟨9, "%join"⟩) (.var ⟨11, "i"⟩))) (.app (.var ⟨10, "%loop"⟩) (.var ⟨7, "i"⟩))))))) (.app (.var ⟨14, "count"⟩) (.int 5)))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨6, "n"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨8, "i"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨11, "i"⟩, { int := (.ofItv (.range (.fin 0) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨10, "%loop"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
