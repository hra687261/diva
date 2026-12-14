import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨15, "halve"⟩ (.lam ⟨8, "x"⟩ (.letin ⟨10, "%join"⟩ (.lam ⟨9, "x"⟩ (.var ⟨9, "x"⟩)) (.letrec ⟨11, "%loop"⟩ ⟨12, "x"⟩ (.ite (.binop .gt (.var ⟨12, "x"⟩) (.int 0)) (.letin ⟨14, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .div (.var ⟨12, "x"⟩) (.int 2)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨11, "%loop"⟩) (.var ⟨14, "x"⟩))) (.app (.var ⟨10, "%join"⟩) (.var ⟨12, "x"⟩))) (.app (.var ⟨11, "%loop"⟩) (.var ⟨8, "x"⟩))))) (.letin ⟨24, "grow"⟩ (.lam ⟨17, "x"⟩ (.letin ⟨19, "%join"⟩ (.lam ⟨18, "x"⟩ (.var ⟨18, "x"⟩)) (.letrec ⟨20, "%loop"⟩ ⟨21, "x"⟩ (.ite (.ite (.binop .gt (.var ⟨21, "x"⟩) (.int 0)) (.binop .lt (.var ⟨21, "x"⟩) (.int 1000)) (.bool false)) (.letin ⟨23, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨21, "x"⟩) (.int 2)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨20, "%loop"⟩) (.var ⟨23, "x"⟩))) (.app (.var ⟨19, "%join"⟩) (.var ⟨21, "x"⟩))) (.app (.var ⟨20, "%loop"⟩) (.var ⟨17, "x"⟩))))) (.letin ⟨26, "_"⟩ (.app (.var ⟨15, "halve"⟩) (.int 37)) (.app (.var ⟨24, "grow"⟩) (.int 3)))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨8, "x"⟩, { int := (.ofItv (.range (.fin 37) (.fin 37))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨9, "x"⟩, { int := (.ofItv (.range (.fin 0) (.fin 0))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨12, "x"⟩, { int := (.ofItv (.range (.fin 0) (.fin 37))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨11, "%loop"⟩, { int := (.ofItv (.range (.fin 0) (.fin 0))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨17, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨18, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 1998))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨21, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 1998))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨20, "%loop"⟩, { int := (.ofItv (.range (.fin 3) (.fin 2147483646))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
