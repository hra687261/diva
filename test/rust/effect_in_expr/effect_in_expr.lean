import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨6, "x"⟩ (.int 1) (.letin ⟨40, "%join"⟩ (.lam ⟨7, "x"⟩ (.lam ⟨8, "y"⟩ (.letin ⟨9, "i"⟩ (.int 0) (.letin ⟨26, "%join"⟩ (.lam ⟨10, "i"⟩ (.lam ⟨11, "z"⟩ (.letin ⟨17, "%join"⟩ (.lam ⟨12, "x"⟩ (.lam ⟨13, "w"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨8, "y"⟩) (.var ⟨11, "z"⟩)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨13, "w"⟩)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨12, "x"⟩)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨18, "%v"⟩ (.var ⟨7, "x"⟩) (.letin ⟨23, "%join"⟩ (.lam ⟨19, "x"⟩ (.lam ⟨20, "%v"⟩ (.letin ⟨22, "w"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨18, "%v"⟩) (.var ⟨20, "%v"⟩)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨17, "%join"⟩) (.var ⟨19, "x"⟩)) (.var ⟨22, "w"⟩))))) (.letin ⟨24, "x"⟩ (.int 10) (.letin ⟨25, "%v"⟩ (.var ⟨24, "x"⟩) (.app (.app (.var ⟨23, "%join"⟩) (.var ⟨24, "x"⟩)) (.var ⟨25, "%v"⟩))))))))) (.letin ⟨27, "%v"⟩ (.var ⟨7, "x"⟩) (.letin ⟨32, "%join"⟩ (.lam ⟨28, "i"⟩ (.lam ⟨29, "%v"⟩ (.letin ⟨31, "z"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨27, "%v"⟩) (.var ⟨29, "%v"⟩)) (.letin ⟨30, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨26, "%join"⟩) (.var ⟨28, "i"⟩)) (.var ⟨31, "z"⟩))))) (.letin ⟨35, "%join"⟩ (.lam ⟨33, "i"⟩ (.letin ⟨34, "%v"⟩ (.var ⟨33, "i"⟩) (.app (.app (.var ⟨32, "%join"⟩) (.var ⟨33, "i"⟩)) (.var ⟨34, "%v"⟩)))) (.letrec ⟨36, "%loop"⟩ ⟨37, "i"⟩ (.ite (.binop .lt (.var ⟨37, "i"⟩) (.int 3)) (.letin ⟨39, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨37, "i"⟩) (.int 1)) (.letin ⟨38, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨36, "%loop"⟩) (.var ⟨39, "i"⟩))) (.app (.var ⟨35, "%join"⟩) (.var ⟨37, "i"⟩))) (.app (.var ⟨36, "%loop"⟩) (.var ⟨9, "i"⟩)))))))))) (.ite (.binop .gt (.var ⟨6, "x"⟩) (.int 0)) (.letin ⟨42, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨6, "x"⟩) (.int 1)) (.letin ⟨41, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨43, "y"⟩ (.var ⟨42, "x"⟩) (.app (.app (.var ⟨40, "%join"⟩) (.var ⟨42, "x"⟩)) (.var ⟨43, "y"⟩)))) .unit)))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨7, "x"⟩, { int := (.ofItv (.range (.fin 2) (.fin 2))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨8, "y"⟩, { int := (.ofItv (.range (.fin 2) (.fin 2))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨10, "i"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨11, "z"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨12, "x"⟩, { int := (.ofItv (.range (.fin 10) (.fin 10))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨13, "w"⟩, { int := (.ofItv (.range (.fin 12) (.fin 12))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨19, "x"⟩, { int := (.ofItv (.range (.fin 10) (.fin 10))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨20, "%v"⟩, { int := (.ofItv (.range (.fin 10) (.fin 10))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨28, "i"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨29, "%v"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨33, "i"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨37, "i"⟩, { int := (.ofItv (.range (.fin 0) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨36, "%loop"⟩, { int := (.ofItv (.range (.fin 29) (.fin 2147483647))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
