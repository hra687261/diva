import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨13, "halve"⟩ (.lam ⟨6, "x"⟩ (.letin ⟨8, "%join"⟩ (.lam ⟨7, "x"⟩ (.var ⟨7, "x"⟩)) (.letrec ⟨9, "%loop"⟩ ⟨10, "x"⟩ (.ite (.binop .gt (.var ⟨10, "x"⟩) (.int 0)) (.letin ⟨12, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .div (.var ⟨10, "x"⟩) (.int 2)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨9, "%loop"⟩) (.var ⟨12, "x"⟩))) (.app (.var ⟨8, "%join"⟩) (.var ⟨10, "x"⟩))) (.app (.var ⟨9, "%loop"⟩) (.var ⟨6, "x"⟩))))) (.letin ⟨22, "grow"⟩ (.lam ⟨15, "x"⟩ (.letin ⟨17, "%join"⟩ (.lam ⟨16, "x"⟩ (.var ⟨16, "x"⟩)) (.letrec ⟨18, "%loop"⟩ ⟨19, "x"⟩ (.ite (.ite (.binop .gt (.var ⟨19, "x"⟩) (.int 0)) (.binop .lt (.var ⟨19, "x"⟩) (.int 1000)) (.bool false)) (.letin ⟨21, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨19, "x"⟩) (.int 2)) (.letin ⟨20, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨18, "%loop"⟩) (.var ⟨21, "x"⟩))) (.app (.var ⟨17, "%join"⟩) (.var ⟨19, "x"⟩))) (.app (.var ⟨18, "%loop"⟩) (.var ⟨15, "x"⟩))))) (.letin ⟨24, "_"⟩ (.app (.var ⟨13, "halve"⟩) (.int 37)) (.app (.var ⟨22, "grow"⟩) (.int 3)))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨6, "x"⟩, { int := (.ofItv (.range (.fin 37) (.fin 37))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨7, "x"⟩, { int := (.ofItv (.range (.fin 0) (.fin 0))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨10, "x"⟩, { int := (.ofItv (.range (.fin 0) (.fin 37))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨9, "%loop"⟩, { int := (.ofItv (.range (.fin 0) (.fin 0))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨15, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨16, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 1998))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨19, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 1998))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨18, "%loop"⟩, { int := (.ofItv (.range (.fin 3) (.fin 2147483646))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
