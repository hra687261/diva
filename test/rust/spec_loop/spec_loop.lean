import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨15, "count"⟩ (.lam ⟨7, "n"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨7, "n"⟩)) (.binop .le (.var ⟨7, "n"⟩) (.int 1000)) (.bool false))) (.letin ⟨8, "i"⟩ (.int 0) (.letin ⟨10, "%join"⟩ (.lam ⟨9, "i"⟩ (.var ⟨9, "i"⟩)) (.letrec ⟨11, "%loop"⟩ ⟨12, "i"⟩ (.ite (.binop .lt (.var ⟨12, "i"⟩) (.var ⟨7, "n"⟩)) (.letin ⟨14, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨12, "i"⟩) (.int 1)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨11, "%loop"⟩) (.var ⟨14, "i"⟩))) (.app (.var ⟨10, "%join"⟩) (.var ⟨12, "i"⟩))) (.app (.var ⟨11, "%loop"⟩) (.var ⟨8, "i"⟩))))))) (.app (.var ⟨15, "count"⟩) (.int 5)))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨7, "n"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨9, "i"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨12, "i"⟩, { int := (.ofItv (.range (.fin 0) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨11, "%loop"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
