import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨7, "x"⟩ (.int 1) (.letin ⟨41, "%join"⟩ (.lam ⟨8, "x"⟩ (.lam ⟨9, "y"⟩ (.letin ⟨10, "i"⟩ (.int 0) (.letin ⟨27, "%join"⟩ (.lam ⟨11, "i"⟩ (.lam ⟨12, "z"⟩ (.letin ⟨18, "%join"⟩ (.lam ⟨13, "x"⟩ (.lam ⟨14, "w"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨9, "y"⟩) (.var ⟨12, "z"⟩)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨14, "w"⟩)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨13, "x"⟩)) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨19, "%v"⟩ (.var ⟨8, "x"⟩) (.letin ⟨24, "%join"⟩ (.lam ⟨20, "x"⟩ (.lam ⟨21, "%v"⟩ (.letin ⟨23, "w"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨19, "%v"⟩) (.var ⟨21, "%v"⟩)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨18, "%join"⟩) (.var ⟨20, "x"⟩)) (.var ⟨23, "w"⟩))))) (.letin ⟨25, "x"⟩ (.int 10) (.letin ⟨26, "%v"⟩ (.var ⟨25, "x"⟩) (.app (.app (.var ⟨24, "%join"⟩) (.var ⟨25, "x"⟩)) (.var ⟨26, "%v"⟩))))))))) (.letin ⟨28, "%v"⟩ (.var ⟨8, "x"⟩) (.letin ⟨33, "%join"⟩ (.lam ⟨29, "i"⟩ (.lam ⟨30, "%v"⟩ (.letin ⟨32, "z"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨28, "%v"⟩) (.var ⟨30, "%v"⟩)) (.letin ⟨31, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨27, "%join"⟩) (.var ⟨29, "i"⟩)) (.var ⟨32, "z"⟩))))) (.letin ⟨36, "%join"⟩ (.lam ⟨34, "i"⟩ (.letin ⟨35, "%v"⟩ (.var ⟨34, "i"⟩) (.app (.app (.var ⟨33, "%join"⟩) (.var ⟨34, "i"⟩)) (.var ⟨35, "%v"⟩)))) (.letrec ⟨37, "%loop"⟩ ⟨38, "i"⟩ (.ite (.binop .lt (.var ⟨38, "i"⟩) (.int 3)) (.letin ⟨40, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨38, "i"⟩) (.int 1)) (.letin ⟨39, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨37, "%loop"⟩) (.var ⟨40, "i"⟩))) (.app (.var ⟨36, "%join"⟩) (.var ⟨38, "i"⟩))) (.app (.var ⟨37, "%loop"⟩) (.var ⟨10, "i"⟩)))))))))) (.ite (.binop .gt (.var ⟨7, "x"⟩) (.int 0)) (.letin ⟨43, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨7, "x"⟩) (.int 1)) (.letin ⟨42, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨44, "y"⟩ (.var ⟨43, "x"⟩) (.app (.app (.var ⟨41, "%join"⟩) (.var ⟨43, "x"⟩)) (.var ⟨44, "y"⟩)))) .unit)))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨8, "x"⟩, { int := (.ofItv (.range (.fin 2) (.fin 2))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨9, "y"⟩, { int := (.ofItv (.range (.fin 2) (.fin 2))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨11, "i"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨12, "z"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨13, "x"⟩, { int := (.ofItv (.range (.fin 10) (.fin 10))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨14, "w"⟩, { int := (.ofItv (.range (.fin 12) (.fin 12))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨20, "x"⟩, { int := (.ofItv (.range (.fin 10) (.fin 10))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨21, "%v"⟩, { int := (.ofItv (.range (.fin 10) (.fin 10))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨29, "i"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨30, "%v"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨34, "i"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨38, "i"⟩, { int := (.ofItv (.range (.fin 0) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨37, "%loop"⟩, { int := (.ofItv (.range (.fin 29) (.fin 29))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
