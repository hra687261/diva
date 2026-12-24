import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨0, "x"⟩ (.int 1) (.letin ⟨22, "%join"⟩ (.lam ⟨1, "x"⟩ (.lam ⟨2, "y"⟩ (.letin ⟨3, "i"⟩ (.int 0) (.letin ⟨4, "%v"⟩ (.var ⟨1, "x"⟩) (.letin ⟨17, "%join"⟩ (.lam ⟨5, "i"⟩ (.letin ⟨6, "%v"⟩ (.var ⟨5, "i"⟩) (.letin ⟨8, "z"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨4, "%v"⟩) (.var ⟨6, "%v"⟩)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨9, "%v"⟩ (.var ⟨1, "x"⟩) (.letin ⟨10, "x"⟩ (.int 10) (.letin ⟨11, "%v"⟩ (.var ⟨10, "x"⟩) (.letin ⟨13, "w"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨9, "%v"⟩) (.var ⟨11, "%v"⟩)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨2, "y"⟩) (.var ⟨8, "z"⟩)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨13, "w"⟩)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨10, "x"⟩)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))))))))) (.letrec ⟨18, "%loop"⟩ ⟨19, "i"⟩ (.ite (.binop .lt (.var ⟨19, "i"⟩) (.int 3)) (.letin ⟨21, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨19, "i"⟩) (.int 1)) (.letin ⟨20, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨18, "%loop"⟩) (.var ⟨21, "i"⟩))) (.app (.var ⟨17, "%join"⟩) (.var ⟨19, "i"⟩))) (.app (.var ⟨18, "%loop"⟩) (.var ⟨3, "i"⟩)))))))) (.ite (.binop .gt (.var ⟨0, "x"⟩) (.int 0)) (.letin ⟨24, "x"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "x"⟩) (.int 1)) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨25, "y"⟩ (.var ⟨24, "x"⟩) (.app (.app (.var ⟨22, "%join"⟩) (.var ⟨24, "x"⟩)) (.var ⟨25, "y"⟩)))) .unit)))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨1, "x"⟩, { int := (.ofItv (.range (.fin 2) (.fin 2))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨2, "y"⟩, { int := (.ofItv (.range (.fin 2) (.fin 2))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨5, "i"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨19, "i"⟩, { int := (.ofItv (.range (.fin 0) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨18, "%loop"⟩, { int := (.ofItv (.range (.fin 29) (.fin 29))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
