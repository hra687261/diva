import Diva.AbsInt.ItvDomain
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin "twice" (.lam "x#0" (.letin "%requires" (.assert (.ite (.binop .le (.int 0) (.var "x#0")) (.binop .le (.var "x#0") (.int 1000)) (.bool false))) (.letin "%r" (.binop .mul (.var "x#0") (.int 2)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))))) (.letin "max" (.lam "a#1" (.lam "b#2" (.letin "%requires" (.assert (.ite (.binop .le (.int 0) (.var "a#1")) (.ite (.binop .le (.var "a#1") (.int 100)) (.ite (.binop .le (.int 0) (.var "b#2")) (.binop .le (.var "b#2") (.int 100)) (.bool false)) (.bool false)) (.bool false))) (.letin "%join" (.lam "_#3" (.var "b#2")) (.ite (.binop .gt (.var "a#1") (.var "b#2")) (.var "a#1") (.app (.var "%join") .unit)))))) (.letin "%r" (.binop .add (.app (.var "twice") (.int 3)) (.app (.app (.var "max") (.int 1)) (.int 2))) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r")))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.Itv := [
  ("x#0", { int := (.range (.fin 3) (.fin 3)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := .bot }),
  ("a#1", { int := (.range (.fin 1) (.fin 1)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := .bot }),
  ("b#2", { int := (.range (.fin 2) (.fin 2)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := .bot }),
  ("_#3", { int := .bot, tt := false, ff := false, unit := true, list := false, fn := false, loc := false, ctor := false, len := .bot })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
