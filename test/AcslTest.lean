import Diva.Acsl

/-! Tests of the ACSL contracts of C functions (`Acsl.parse`). -/

open Diva

/-- The error of the contract `s` of `f x y`, or `""` if it is read. -/
private def err (s : String) : String :=
  match Acsl.parse "f" ["x", "y"] s with
  | .ok _ => ""
  | .error msg => msg

#guard err "/*@ requires x > 0; ensures \\result >= y; */" == ""
-- a name that isn't a parameter
#guard err "/*@ requires z > 0; */" == "`z` isn't a parameter of `f`"
#guard err "/*@ ensures \\result == z; */" == "`z` isn't a parameter of `f`, or `\\result`"
-- `\result` is only in `ensures`
#guard err "/*@ requires \\result > 0; */" ==
  "`\\result` can't be in a `requires`: the function hasn't run yet"

/-- The `requires` of the contract `s` of `f x y`, as DIVA reads them. -/
private def reqs (s : String) : List Term :=
  match Acsl.parse "f" ["x", "y"] s with
  | .ok sp => sp.requires
  | .error _ => []

-- an integer used as a condition is `!= 0`, as in C. So `!x` is `not (x != 0)`
#guard reqs "/*@ requires x; */" == [.binop .ne (.var "x") (.int 0)]
#guard reqs "/*@ requires !x; */" == [.not (.binop .ne (.var "x") (.int 0))]
#guard reqs "/*@ requires x && y > 0; */" ==
  [.and (.binop .ne (.var "x") (.int 0)) (.binop .gt (.var "y") (.int 0))]
-- `==` may compare two conditions
#guard reqs "/*@ requires (x > 0) == (y > 0); */" ==
  [.binop .eq (.binop .gt (.var "x") (.int 0)) (.binop .gt (.var "y") (.int 0))]
-- a condition isn't a number
#guard err "/*@ requires (x > 0) + 1 == 2; */" == "a comparison can't be used as a number"
