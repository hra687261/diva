import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨0, "x"⟩ (.int 1) (.letin ⟨34, "%join"⟩ (.lam ⟨1, "x"⟩ (.lam ⟨2, "y"⟩ (.letin ⟨3, "i"⟩ (.int 0) (.letin ⟨20, "%join"⟩ (.lam ⟨4, "i"⟩ (.lam ⟨5, "z"⟩ (.letin ⟨11, "%join"⟩ (.lam ⟨6, "x"⟩ (.lam ⟨7, "w"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨2, "y"⟩) (.var ⟨5, "z"⟩)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨7, "w"⟩)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨6, "x"⟩)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨12, "%v"⟩ (.var ⟨1, "x"⟩) (.letin ⟨17, "%join"⟩ (.lam ⟨13, "x"⟩ (.lam ⟨14, "%v"⟩ (.letin ⟨16, "w"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨12, "%v"⟩) (.var ⟨14, "%v"⟩)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨11, "%join"⟩) (.var ⟨13, "x"⟩)) (.var ⟨16, "w"⟩))))) (.letin ⟨18, "x"⟩ (.int 10) (.letin ⟨19, "%v"⟩ (.var ⟨18, "x"⟩) (.app (.app (.var ⟨17, "%join"⟩) (.var ⟨18, "x"⟩)) (.var ⟨19, "%v"⟩))))))))) (.letin ⟨21, "%v"⟩ (.var ⟨1, "x"⟩) (.letin ⟨26, "%join"⟩ (.lam ⟨22, "i"⟩ (.lam ⟨23, "%v"⟩ (.letin ⟨25, "z"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨21, "%v"⟩) (.var ⟨23, "%v"⟩)) (.letin ⟨24, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨20, "%join"⟩) (.var ⟨22, "i"⟩)) (.var ⟨25, "z"⟩))))) (.letin ⟨29, "%join"⟩ (.lam ⟨27, "i"⟩ (.letin ⟨28, "%v"⟩ (.var ⟨27, "i"⟩) (.app (.app (.var ⟨26, "%join"⟩) (.var ⟨27, "i"⟩)) (.var ⟨28, "%v"⟩)))) (.letrec ⟨30, "%loop"⟩ ⟨31, "i"⟩ (.ite (.binop .lt (.var ⟨31, "i"⟩) (.int 3)) (.letin ⟨33, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨31, "i"⟩) (.int 1)) (.letin ⟨32, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨30, "%loop"⟩) (.var ⟨33, "i"⟩))) (.app (.var ⟨29, "%join"⟩) (.var ⟨31, "i"⟩))) (.app (.var ⟨30, "%loop"⟩) (.var ⟨3, "i"⟩)))))))))) (.ite (.binop .gt (.var ⟨0, "x"⟩) (.int 0)) (.letin ⟨36, "x"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "x"⟩) (.int 1)) (.letin ⟨35, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨37, "y"⟩ (.var ⟨36, "x"⟩) (.app (.app (.var ⟨34, "%join"⟩) (.var ⟨36, "x"⟩)) (.var ⟨37, "y"⟩)))) .unit)))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨1, "x"⟩, { int := (.ofItv (.range (.fin 2) (.fin 2))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨2, "y"⟩, { int := (.ofItv (.range (.fin 2) (.fin 2))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨4, "i"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨5, "z"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨6, "x"⟩, { int := (.ofItv (.range (.fin 10) (.fin 10))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨7, "w"⟩, { int := (.ofItv (.range (.fin 12) (.fin 12))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨13, "x"⟩, { int := (.ofItv (.range (.fin 10) (.fin 10))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨14, "%v"⟩, { int := (.ofItv (.range (.fin 10) (.fin 10))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨22, "i"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨23, "%v"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨27, "i"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨31, "i"⟩, { int := (.ofItv (.range (.fin 0) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨30, "%loop"⟩, { int := (.ofItv (.range (.fin 29) (.fin 29))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
