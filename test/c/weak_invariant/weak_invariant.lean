import Diva.AbsInt.ItvDomain
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin "down" (.lam "n#0" (.letin "%requires" (.assert (.ite (.binop .le (.int 0) (.var "n#0")) (.binop .le (.var "n#0") (.int 1000)) (.bool false))) (.letin "%join" (.lam "n#1" (.var "n#1")) (.letrec "%loop#2" "n#3" (.ite (.binop .gt (.var "n#3") (.int 0)) (.letin "n" (.letin "%r" (.binop .sub (.var "n#3") (.int 1)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.app (.var "%loop#2") (.var "n"))) (.app (.var "%join") (.var "n#3"))) (.app (.var "%loop#2") (.var "n#0")))))) (.app (.var "down") (.int 5)))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.Itv := [
  ("n#0", { int := (.range (.fin 5) (.fin 5)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := .bot }),
  ("n#1", { int := (.range (.fin 0) (.fin 0)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := .bot }),
  ("n#3", { int := (.range (.fin 0) (.fin 5)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := .bot }),
  ("$%loop#2", { int := (.range .negInf (.fin 0)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := .bot })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
