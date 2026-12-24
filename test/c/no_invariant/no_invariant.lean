import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨7, "halve"⟩ (.lam ⟨0, "x"⟩ (.letin ⟨2, "%join"⟩ (.lam ⟨1, "x"⟩ (.var ⟨1, "x"⟩)) (.letrec ⟨3, "%loop"⟩ ⟨4, "x"⟩ (.ite (.binop .gt (.var ⟨4, "x"⟩) (.int 0)) (.letin ⟨6, "x"⟩ (.letin ⟨-5, "%r"⟩ (.binop .div (.var ⟨4, "x"⟩) (.int 2)) (.letin ⟨5, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨3, "%loop"⟩) (.var ⟨6, "x"⟩))) (.app (.var ⟨2, "%join"⟩) (.var ⟨4, "x"⟩))) (.app (.var ⟨3, "%loop"⟩) (.var ⟨0, "x"⟩))))) (.letin ⟨16, "grow"⟩ (.lam ⟨9, "x"⟩ (.letin ⟨11, "%join"⟩ (.lam ⟨10, "x"⟩ (.var ⟨10, "x"⟩)) (.letrec ⟨12, "%loop"⟩ ⟨13, "x"⟩ (.ite (.ite (.binop .gt (.var ⟨13, "x"⟩) (.int 0)) (.binop .lt (.var ⟨13, "x"⟩) (.int 1000)) (.bool false)) (.letin ⟨15, "x"⟩ (.letin ⟨-5, "%r"⟩ (.binop .mul (.var ⟨13, "x"⟩) (.int 2)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨12, "%loop"⟩) (.var ⟨15, "x"⟩))) (.app (.var ⟨11, "%join"⟩) (.var ⟨13, "x"⟩))) (.app (.var ⟨12, "%loop"⟩) (.var ⟨9, "x"⟩))))) (.letin ⟨18, "_"⟩ (.app (.var ⟨7, "halve"⟩) (.int 37)) (.app (.var ⟨16, "grow"⟩) (.int 3)))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "x"⟩, { int := (.ofItv (.range (.fin 37) (.fin 37))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨1, "x"⟩, { int := (.ofItv (.range (.fin 0) (.fin 0))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨4, "x"⟩, { int := ⟨(.range (.fin 0) (.fin 37)), [(19, 36)]⟩, tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨3, "%loop"⟩, { int := (.ofItv (.range (.fin 0) (.fin 0))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨9, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨10, "x"⟩, { int := (.ofItv (.range (.fin 1000) (.fin 1998))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨13, "x"⟩, { int := ⟨(.range (.fin 3) (.fin 1998)), [(4, 5)]⟩, tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨12, "%loop"⟩, { int := (.ofItv (.range (.fin 1000) (.fin 2147483646))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
