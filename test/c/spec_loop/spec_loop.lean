import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨16, "count"⟩ (.lam ⟨8, "n"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨8, "n"⟩)) (.binop .le (.var ⟨8, "n"⟩) (.int 1000)) (.bool false))) (.letin ⟨9, "i"⟩ (.int 0) (.letin ⟨11, "%join"⟩ (.lam ⟨10, "i"⟩ (.var ⟨10, "i"⟩)) (.letrec ⟨12, "%loop"⟩ ⟨13, "i"⟩ (.ite (.binop .lt (.var ⟨13, "i"⟩) (.var ⟨8, "n"⟩)) (.letin ⟨15, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨13, "i"⟩) (.int 1)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨12, "%loop"⟩) (.var ⟨15, "i"⟩))) (.app (.var ⟨11, "%join"⟩) (.var ⟨13, "i"⟩))) (.app (.var ⟨12, "%loop"⟩) (.var ⟨9, "i"⟩))))))) (.app (.var ⟨16, "count"⟩) (.int 5)))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨8, "n"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨10, "i"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨13, "i"⟩, { int := (.ofItv (.range (.fin 0) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨12, "%loop"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
