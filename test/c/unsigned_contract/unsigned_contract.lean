import Diva.AbsInt.ItvDomain
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin "digit" (.lam "x#0" (.binop .mod (.var "x#0") (.int 10))) (.letin "dec" (.lam "x#1" (.binop .mod (.binop .add (.binop .sub (.var "x#1") (.int 1)) (.int 4294967296)) (.int 4294967296))) (.letin "%c" (.app (.var "digit") (.app (.var "dec") (.int 0))) (.ite (.binop .le (.var "%c") (.int 2147483647)) (.var "%c") (.binop .sub (.var "%c") (.int 4294967296))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.Itv := [
  ("x#0", { int := (.range (.fin 0) (.fin 4294967295)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := .bot }),
  ("x#1", { int := (.range (.fin 0) (.fin 0)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := .bot })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
