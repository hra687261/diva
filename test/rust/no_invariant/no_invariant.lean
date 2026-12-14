import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨14, "halve"⟩ (.lam ⟨7, "x"⟩ (.letin ⟨9, "%join"⟩ (.lam ⟨8, "x"⟩ (.var ⟨8, "x"⟩)) (.letrec ⟨10, "%loop"⟩ ⟨11, "x"⟩ (.ite (.binop .gt (.var ⟨11, "x"⟩) (.int 0)) (.letin ⟨13, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .div (.var ⟨11, "x"⟩) (.int 2)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨10, "%loop"⟩) (.var ⟨13, "x"⟩))) (.app (.var ⟨9, "%join"⟩) (.var ⟨11, "x"⟩))) (.app (.var ⟨10, "%loop"⟩) (.var ⟨7, "x"⟩))))) (.letin ⟨23, "grow"⟩ (.lam ⟨16, "x"⟩ (.letin ⟨18, "%join"⟩ (.lam ⟨17, "x"⟩ (.var ⟨17, "x"⟩)) (.letrec ⟨19, "%loop"⟩ ⟨20, "x"⟩ (.ite (.ite (.binop .gt (.var ⟨20, "x"⟩) (.int 0)) (.binop .lt (.var ⟨20, "x"⟩) (.int 1000)) (.bool false)) (.letin ⟨22, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨20, "x"⟩) (.int 2)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨19, "%loop"⟩) (.var ⟨22, "x"⟩))) (.app (.var ⟨18, "%join"⟩) (.var ⟨20, "x"⟩))) (.app (.var ⟨19, "%loop"⟩) (.var ⟨16, "x"⟩))))) (.letin ⟨25, "_"⟩ (.app (.var ⟨14, "halve"⟩) (.int 37)) (.app (.var ⟨23, "grow"⟩) (.int 3)))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨7, "x"⟩, { int := (.ofItv (.range (.fin 37) (.fin 37))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨8, "x"⟩, { int := (.ofItv (.range (.fin 0) (.fin 0))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨11, "x"⟩, { int := (.ofItv (.range (.fin 0) (.fin 37))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨10, "%loop"⟩, { int := (.ofItv (.range (.fin 0) (.fin 0))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨16, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨17, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 1998))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨20, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 1998))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨19, "%loop"⟩, { int := (.ofItv (.range (.fin 3) (.fin 2147483646))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
