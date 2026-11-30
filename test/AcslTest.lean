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
