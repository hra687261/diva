import Diva.AbsInt.ItvDomain
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin "halve" (.lam "x#0" (.letin "%join" (.lam "x#1" (.var "x#1")) (.letrec "%loop#2" "x#3" (.ite (.binop .gt (.var "x#3") (.int 0)) (.letin "x" (.letin "%r" (.binop .div (.var "x#3") (.int 2)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.app (.var "%loop#2") (.var "x"))) (.app (.var "%join") (.var "x#3"))) (.app (.var "%loop#2") (.var "x#0"))))) (.letin "grow" (.lam "x#4" (.letin "%join" (.lam "x#5" (.var "x#5")) (.letrec "%loop%2#6" "x#7" (.ite (.ite (.binop .gt (.var "x#7") (.int 0)) (.binop .lt (.var "x#7") (.int 1000)) (.bool false)) (.letin "x" (.letin "%r" (.binop .mul (.var "x#7") (.int 2)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.app (.var "%loop%2#6") (.var "x"))) (.app (.var "%join") (.var "x#7"))) (.app (.var "%loop%2#6") (.var "x#4"))))) (.letin "_" (.app (.var "halve") (.int 37)) (.app (.var "grow") (.int 3)))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.Itv := [
  ("x#0", { int := (.range (.fin 37) (.fin 37)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := .bot }),
  ("x#1", { int := (.range (.fin 0) (.fin 0)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := .bot }),
  ("x#3", { int := (.range (.fin 0) (.fin 37)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := .bot }),
  ("$%loop#2", { int := (.range .negInf (.fin 0)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := .bot }),
  ("x#4", { int := (.range (.fin 3) (.fin 3)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := .bot }),
  ("x#5", { int := (.range (.fin 3) (.fin 1998)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := .bot }),
  ("x#7", { int := (.range (.fin 3) (.fin 1998)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := .bot }),
  ("$%loop%2#6", { int := (.range (.fin 3) .posInf), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := .bot })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
