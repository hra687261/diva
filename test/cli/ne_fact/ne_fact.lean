import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨2, "g"⟩ (.lam ⟨0, "x"⟩ (.lam ⟨1, "y"⟩ (.ite (.binop .le (.var ⟨0, "x"⟩) (.var ⟨1, "y"⟩)) (.ite (.binop .ne (.var ⟨0, "x"⟩) (.var ⟨1, "y"⟩)) (.assert (.binop .le (.binop .add (.var ⟨0, "x"⟩) (.int 1)) (.var ⟨1, "y"⟩))) .unit) .unit))) (.letrec ⟨3, "loop"⟩ ⟨4, "i"⟩ (.ite (.binop .le (.var ⟨4, "i"⟩) (.int 10)) (.letin ⟨5, "_"⟩ (.app (.app (.var ⟨2, "g"⟩) (.var ⟨4, "i"⟩)) (.binop .sub (.int 10) (.var ⟨4, "i"⟩))) (.app (.var ⟨3, "loop"⟩) (.binop .add (.var ⟨4, "i"⟩) (.int 1)))) .unit) (.app (.var ⟨3, "loop"⟩) (.int 0))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "x"⟩, { int := (.ofItv (.range (.fin 0) (.fin 10))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨1, "y"⟩, { int := (.ofItv (.range (.fin 0) (.fin 10))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨4, "i"⟩, { int := (.ofItv (.range (.fin 0) (.fin 11))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨3, "loop"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := true, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := true) (by decide +kernel)
