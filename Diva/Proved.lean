import Diva.Core.Interp
import Diva.AbsInt.ItvUnion
import Diva.Verify.OptSound
import Diva.Verify.Wp

/-!
# What DIVA proves

This file restates the main theorems of DIVA, with their full statements, so that they
can be read in one place. Each theorem is about `Eval`, the semantics of the core
language. So the trusted part is `Core/Ast.lean`, `Core/Semantics.lean` and Lean's
kernel. The rest is either proved against `Eval`, or writes Lean files that Lean checks.

The `#print axioms` lines print, at build time, the axioms that each proof uses. A
`sorryAx` there would mean that the proof isn't finished.
-/

namespace Diva.Proved

open AbsInt Opt

/-- `diva run`: a result of the interpreter is a result that the semantics allows. -/
theorem run_sound {fuel : Nat} {ρ : Env} {μ μ' : Store} {e : Expr} {r : Outcome}
    (h : eval fuel ρ μ e = some (r, μ')) : Eval ρ μ e r μ' :=
  eval_sound h

/-- `diva check` and `diva cert`: if the checker `mayFail` accepts the program `e` with
    the hints `H`, no run of `e` ends in an error, whatever `H` is. -/
theorem check_sound {H : Hints ItvUnion} {e : Expr} {μ μ' : Store} {k : Err}
    (h : mayFail H [] e = false) : ¬ Eval [] μ e (.err k) μ' :=
  safe h

/-- `diva opt`: the optimised program `opt H false [] e` is equivalent to `e`,
    whatever the hints `H` are. `Equiv` says that each program gives an outcome iff the
    other one does, and that the two outcomes are related. -/
theorem opt_sound (H : Hints ItvUnion) (e : Expr) :
    Equiv H false e (opt H false ([] : AEnv ItvUnion) e) :=
  opt_correct H e

/-- `diva opt` on a program that the checker accepts: the checks are also removed
    (`opt H true`), and the result is still equivalent to `e`. -/
theorem opt_erase_sound (H : Hints ItvUnion) (e : Expr) (h : mayFail H ([] : AEnv ItvUnion) e = false) :
    Equiv H true e (opt H true ([] : AEnv ItvUnion) e) :=
  opt_erase_correct_of_mayFail H e h

/-- `diva prove`, for a function `g` of `Γ`: if the proof obligations of the functions
    `Γ` hold, a call of `g` on arguments that satisfy its `requires` gives a value that
    satisfies its `ensures`. -/
theorem prove_function_sound {S : Contracts} {g : RecFun} {Γ : List RecFun}
    (h : Verified S Γ) (hg : g ∈ Γ) : g.Meets :=
  RecFun.meets_of_verified h hg

/-- `diva prove`, for an expression `e`: if `wp` holds for `e` and the functions `Γ`
    meet their contracts, every run of `e` gives a value that satisfies `Q`. In
    particular, `e` doesn't fail. -/
theorem prove_expr_sound {S : Contracts} {Γ : List RecFun} {e : Expr} {Q : Post} {ρ : Env}
    {μ : Store} (hv : Verified S Γ) (h : wp S Γ e (fun c μ => Q c.value μ) ρ μ) :
    Holds e Q ρ μ :=
  Holds.of_wp hv h

#print axioms run_sound
#print axioms check_sound
#print axioms opt_sound
#print axioms opt_erase_sound
#print axioms prove_function_sound
#print axioms prove_expr_sound

end Diva.Proved
