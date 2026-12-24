import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letrec ⟨0, "g"⟩ ⟨1, "n"⟩ (.lam ⟨2, "x"⟩ (.ite (.binop .le (.var ⟨1, "n"⟩) (.int 0)) (.var ⟨2, "x"⟩) (.app (.app (.var ⟨0, "g"⟩) (.binop .sub (.var ⟨1, "n"⟩) (.int 1))) (.binop .add (.binop .mul (.var ⟨2, "x"⟩) (.var ⟨2, "x"⟩)) (.int 1))))) (.letin ⟨3, "d"⟩ (.app (.app (.var ⟨0, "g"⟩) (.int 3)) (.int 1)) (.letin ⟨4, "q"⟩ (.binop .div (.int 100) (.var ⟨3, "d"⟩)) (.letin ⟨6, "pos"⟩ (.lam ⟨5, "x"⟩ (.ite (.binop .gt (.var ⟨5, "x"⟩) (.int 0)) (.var ⟨5, "x"⟩) (.int 1))) (.letin ⟨7, "r"⟩ (.binop .div (.int 60) (.app (.var ⟨6, "pos"⟩) (.binop .sub (.int 0) (.int 5)))) (.binop .add (.var ⟨4, "q"⟩) (.var ⟨7, "r"⟩)))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨1, "n"⟩, { int := (.ofItv (.range (.fin 0) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨0, "g"⟩, { int := (.ofItv (.range (.fin 1) .posInf)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨2, "x"⟩, { int := (.ofItv (.range (.fin 1) .posInf)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨5, "x"⟩, { int := (.ofItv (.range (.fin (-5)) (.fin (-5)))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
