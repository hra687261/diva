import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letrec ⟨8, "g"⟩ ⟨9, "n"⟩ (.lam ⟨10, "x"⟩ (.ite (.binop .le (.var ⟨9, "n"⟩) (.int 0)) (.var ⟨10, "x"⟩) (.app (.app (.var ⟨8, "g"⟩) (.binop .sub (.var ⟨9, "n"⟩) (.int 1))) (.binop .add (.binop .mul (.var ⟨10, "x"⟩) (.var ⟨10, "x"⟩)) (.int 1))))) (.letin ⟨11, "d"⟩ (.app (.app (.var ⟨8, "g"⟩) (.int 3)) (.int 1)) (.letin ⟨12, "q"⟩ (.binop .div (.int 100) (.var ⟨11, "d"⟩)) (.letin ⟨14, "pos"⟩ (.lam ⟨13, "x"⟩ (.ite (.binop .gt (.var ⟨13, "x"⟩) (.int 0)) (.var ⟨13, "x"⟩) (.int 1))) (.letin ⟨15, "r"⟩ (.binop .div (.int 60) (.app (.var ⟨14, "pos"⟩) (.binop .sub (.int 0) (.int 5)))) (.binop .add (.var ⟨12, "q"⟩) (.var ⟨15, "r"⟩)))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨9, "n"⟩, { int := (.ofItv (.range (.fin 0) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨8, "g"⟩, { int := (.ofItv (.range (.fin 1) .posInf)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨10, "x"⟩, { int := (.ofItv (.range (.fin 1) .posInf)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨13, "x"⟩, { int := (.ofItv (.range (.fin (-5)) (.fin (-5)))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
