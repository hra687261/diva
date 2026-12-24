import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letrec ⟨0, "loop"⟩ ⟨1, "i"⟩ (.lam ⟨2, "n"⟩ (.ite (.binop .lt (.var ⟨1, "i"⟩) (.var ⟨2, "n"⟩)) (.letin ⟨3, "_"⟩ (.assert (.binop .le (.binop .add (.var ⟨1, "i"⟩) (.int 1)) (.var ⟨2, "n"⟩))) (.app (.app (.var ⟨0, "loop"⟩) (.binop .add (.var ⟨1, "i"⟩) (.int 1))) (.var ⟨2, "n"⟩))) .unit)) (.letin ⟨-1, "_"⟩ (.app (.app (.var ⟨0, "loop"⟩) (.int 0)) (.int 5)) (.app (.app (.var ⟨0, "loop"⟩) (.int 0)) (.int 10))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨1, "i"⟩, { int := (.ofItv (.range (.fin 0) (.fin 10))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨0, "loop"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := true, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨2, "n"⟩, { int := ⟨(.range (.fin 5) (.fin 10)), [(6, 9)]⟩, tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := true) (by decide +kernel)
