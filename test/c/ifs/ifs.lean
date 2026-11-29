import Diva.AbsInt.ItvDomain
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin "clamp" (.lam "x#0" (.lam "lo#1" (.lam "hi#2" (.letin "r" (.var "x#0") (.ite (.binop .lt (.var "x#0") (.var "lo#1")) (.letin "r" (.var "lo#1") (.letin "%call" .unit (.letin "r" (.var "r") (.var "r")))) (.ite (.binop .gt (.var "x#0") (.var "hi#2")) (.letin "r" (.var "hi#2") (.letin "%call" .unit (.letin "r" (.var "r") (.letin "%call" .unit (.letin "r" (.var "r") (.var "r")))))) (.letin "%call" .unit (.letin "r" (.var "r") (.letin "%call" .unit (.letin "r" (.var "r") (.var "r"))))))))))) (.letin "a" (.int 5) (.letin "b" (.int 0) (.ite (.binop .gt (.var "a") (.int 3)) (.letin "b" (.letin "%r" (.binop .mul (.var "a") (.int 2)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.letin "a" (.int 1) (.letin "%call" .unit (.letin "b" (.var "b") (.letin "a" (.var "a") (.ite (.binop .eq (.var "b") (.int 0)) (.letin "%r" (.binop .div (.int 1) (.var "b")) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.letin "%call" .unit (.letin "_" .unit (.letin "%r" (.binop .add (.letin "%r" (.binop .mul (.var "a") (.int 100)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.var "b")) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))))))))))) (.letin "b" (.int 7) (.letin "%call" .unit (.letin "b" (.var "b") (.letin "a" (.var "a") (.ite (.binop .eq (.var "b") (.int 0)) (.letin "%r" (.binop .div (.int 1) (.var "b")) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.letin "%call" .unit (.letin "_" .unit (.letin "%r" (.binop .add (.letin "%r" (.binop .mul (.var "a") (.int 100)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.var "b")) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))))))))))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.Itv := [
  ("x#0", { int := .bot, tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := .bot }),
  ("lo#1", { int := .bot, tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := .bot }),
  ("hi#2", { int := .bot, tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := .bot })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
