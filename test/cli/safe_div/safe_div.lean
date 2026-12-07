import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letrec ⟨6, "g"⟩ ⟨7, "n"⟩ (.lam ⟨8, "x"⟩ (.ite (.binop .le (.var ⟨7, "n"⟩) (.int 0)) (.var ⟨8, "x"⟩) (.app (.app (.var ⟨6, "g"⟩) (.binop .sub (.var ⟨7, "n"⟩) (.int 1))) (.binop .add (.binop .mul (.var ⟨8, "x"⟩) (.var ⟨8, "x"⟩)) (.int 1))))) (.letin ⟨9, "d"⟩ (.app (.app (.var ⟨6, "g"⟩) (.int 3)) (.int 1)) (.letin ⟨10, "q"⟩ (.binop .div (.int 100) (.var ⟨9, "d"⟩)) (.letin ⟨12, "pos"⟩ (.lam ⟨11, "x"⟩ (.ite (.binop .gt (.var ⟨11, "x"⟩) (.int 0)) (.var ⟨11, "x"⟩) (.int 1))) (.letin ⟨13, "r"⟩ (.binop .div (.int 60) (.app (.var ⟨12, "pos"⟩) (.binop .sub (.int 0) (.int 5)))) (.binop .add (.var ⟨10, "q"⟩) (.var ⟨13, "r"⟩)))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨7, "n"⟩, { int := (.ofItv (.range (.fin 0) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨6, "g"⟩, { int := (.ofItv (.range (.fin 1) .posInf)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨8, "x"⟩, { int := (.ofItv (.range (.fin 1) .posInf)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨11, "x"⟩, { int := (.ofItv (.range (.fin (-5)) (.fin (-5)))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
