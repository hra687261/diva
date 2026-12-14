import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letrec ⟨7, "g"⟩ ⟨8, "n"⟩ (.lam ⟨9, "x"⟩ (.ite (.binop .le (.var ⟨8, "n"⟩) (.int 0)) (.var ⟨9, "x"⟩) (.app (.app (.var ⟨7, "g"⟩) (.binop .sub (.var ⟨8, "n"⟩) (.int 1))) (.binop .add (.binop .mul (.var ⟨9, "x"⟩) (.var ⟨9, "x"⟩)) (.int 1))))) (.letin ⟨10, "d"⟩ (.app (.app (.var ⟨7, "g"⟩) (.int 3)) (.int 1)) (.letin ⟨11, "q"⟩ (.binop .div (.int 100) (.var ⟨10, "d"⟩)) (.letin ⟨13, "pos"⟩ (.lam ⟨12, "x"⟩ (.ite (.binop .gt (.var ⟨12, "x"⟩) (.int 0)) (.var ⟨12, "x"⟩) (.int 1))) (.letin ⟨14, "r"⟩ (.binop .div (.int 60) (.app (.var ⟨13, "pos"⟩) (.binop .sub (.int 0) (.int 5)))) (.binop .add (.var ⟨11, "q"⟩) (.var ⟨14, "r"⟩)))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨8, "n"⟩, { int := (.ofItv (.range (.fin 0) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨7, "g"⟩, { int := (.ofItv (.range (.fin 1) .posInf)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨9, "x"⟩, { int := (.ofItv (.range (.fin 1) .posInf)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨12, "x"⟩, { int := (.ofItv (.range (.fin (-5)) (.fin (-5)))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
