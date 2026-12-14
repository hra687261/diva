import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨8, "x"⟩ (.int 1) (.letin ⟨42, "%join"⟩ (.lam ⟨9, "x"⟩ (.lam ⟨10, "y"⟩ (.letin ⟨11, "i"⟩ (.int 0) (.letin ⟨28, "%join"⟩ (.lam ⟨12, "i"⟩ (.lam ⟨13, "z"⟩ (.letin ⟨19, "%join"⟩ (.lam ⟨14, "x"⟩ (.lam ⟨15, "w"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨10, "y"⟩) (.var ⟨13, "z"⟩)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨15, "w"⟩)) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨14, "x"⟩)) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨20, "%v"⟩ (.var ⟨9, "x"⟩) (.letin ⟨25, "%join"⟩ (.lam ⟨21, "x"⟩ (.lam ⟨22, "%v"⟩ (.letin ⟨24, "w"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨20, "%v"⟩) (.var ⟨22, "%v"⟩)) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨19, "%join"⟩) (.var ⟨21, "x"⟩)) (.var ⟨24, "w"⟩))))) (.letin ⟨26, "x"⟩ (.int 10) (.letin ⟨27, "%v"⟩ (.var ⟨26, "x"⟩) (.app (.app (.var ⟨25, "%join"⟩) (.var ⟨26, "x"⟩)) (.var ⟨27, "%v"⟩))))))))) (.letin ⟨29, "%v"⟩ (.var ⟨9, "x"⟩) (.letin ⟨34, "%join"⟩ (.lam ⟨30, "i"⟩ (.lam ⟨31, "%v"⟩ (.letin ⟨33, "z"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨29, "%v"⟩) (.var ⟨31, "%v"⟩)) (.letin ⟨32, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨28, "%join"⟩) (.var ⟨30, "i"⟩)) (.var ⟨33, "z"⟩))))) (.letin ⟨37, "%join"⟩ (.lam ⟨35, "i"⟩ (.letin ⟨36, "%v"⟩ (.var ⟨35, "i"⟩) (.app (.app (.var ⟨34, "%join"⟩) (.var ⟨35, "i"⟩)) (.var ⟨36, "%v"⟩)))) (.letrec ⟨38, "%loop"⟩ ⟨39, "i"⟩ (.ite (.binop .lt (.var ⟨39, "i"⟩) (.int 3)) (.letin ⟨41, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨39, "i"⟩) (.int 1)) (.letin ⟨40, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨38, "%loop"⟩) (.var ⟨41, "i"⟩))) (.app (.var ⟨37, "%join"⟩) (.var ⟨39, "i"⟩))) (.app (.var ⟨38, "%loop"⟩) (.var ⟨11, "i"⟩)))))))))) (.ite (.binop .gt (.var ⟨8, "x"⟩) (.int 0)) (.letin ⟨44, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨8, "x"⟩) (.int 1)) (.letin ⟨43, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨45, "y"⟩ (.var ⟨44, "x"⟩) (.app (.app (.var ⟨42, "%join"⟩) (.var ⟨44, "x"⟩)) (.var ⟨45, "y"⟩)))) .unit)))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨9, "x"⟩, { int := (.ofItv (.range (.fin 2) (.fin 2))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨10, "y"⟩, { int := (.ofItv (.range (.fin 2) (.fin 2))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨12, "i"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨13, "z"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨14, "x"⟩, { int := (.ofItv (.range (.fin 10) (.fin 10))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨15, "w"⟩, { int := (.ofItv (.range (.fin 12) (.fin 12))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨21, "x"⟩, { int := (.ofItv (.range (.fin 10) (.fin 10))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨22, "%v"⟩, { int := (.ofItv (.range (.fin 10) (.fin 10))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨30, "i"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨31, "%v"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨35, "i"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨39, "i"⟩, { int := (.ofItv (.range (.fin 0) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨38, "%loop"⟩, { int := (.ofItv (.range (.fin 29) (.fin 29))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
