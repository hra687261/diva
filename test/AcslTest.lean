import Diva.Frontend.Acsl

/-! Tests of the ACSL contracts of C functions (`Acsl.parse`). -/

open Diva

/-- The C types of the tests: `point`, a struct with the fields `a` and `b`, and `int`. -/
private inductive CType where
  | point
  | int

/-- The types of the names: `x` is a `point`, and `y` an `int`. -/
private def types : Acsl.Types CType where
  name? := fun
    | "x" => some .point
    | "y" => some .int
    | _ => none
  fields? := fun
    | .point => some [("a", some .int), ("b", some .int)]
    | .int => none
  text := fun
    | .point => "struct point"
    | .int => "int"

/-- The error of the contract `s` of `f x y`, or `""` if it is read. -/
private def err (s : String) : String :=
  match Acsl.parse types "f" ["x", "y"] s with
  | .ok _ => ""
  | .error (_, e) => e.msg

#guard err "/*@ requires x > 0; ensures \\result >= y; */" == ""
-- the names are checked by the frontend (`Resolve`), not here
#guard err "/*@ requires z > 0; */" == ""

/-- The `requires` of the contract `s` of `f x y`, as DIVA reads them. -/
private def reqs (s : String) : List Src.Term :=
  match Acsl.parse types "f" ["x", "y"] s with
  | .ok sp => Clause.terms sp.requires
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

-- `a ==> b` is `!a || b`
#guard reqs "/*@ requires x > 0 ==> y > 0; */" ==
  [.or (.not (.binop .gt (.var "x") (.int 0))) (.binop .gt (.var "y") (.int 0))]
-- `a <==> b` is `(a && b) || (!a && !b)`
#guard reqs "/*@ requires x > 0 <==> y > 0; */" ==
  let a : Src.Term := .binop .gt (.var "x") (.int 0)
  let b : Src.Term := .binop .gt (.var "y") (.int 0)
  [.or (.and a b) (.and (.not a) (.not b))]
-- chained comparisons: `0 <= x < y` is `0 <= x && x < y`
#guard reqs "/*@ requires 0 <= x < y; */" ==
  [.and (.binop .le (.int 0) (.var "x")) (.binop .lt (.var "x") (.var "y"))]
-- `==` and `<=` aren't read in `==>` and `<==>`
#guard reqs "/*@ requires x == 1 ==> y <= 2; */" ==
  [.or (.not (.binop .eq (.var "x") (.int 1))) (.binop .le (.var "y") (.int 2))]
-- `assigns \nothing` always holds: it is accepted, and gives no clause
#guard reqs "/*@ requires x > 0; assigns \\nothing; */" == [.binop .gt (.var "x") (.int 0)]
#guard err "/*@ assigns x; */" != ""

/-- Where the contract `s` of `f x y` fails: its byte, from the start of the contract. -/
private def errAt (s : String) : Nat :=
  match Acsl.parse types "f" ["x", "y"] s with
  | .ok _ => 0
  | .error (p, _) => p

-- a parse error is where the term fails (`>>`), not at the start of its clause
#guard errAt "/*@ requires x > 0;\n    ensures \\result >> 0; */" == 40

-- a parameter named `result` and `\result` are two names
#guard (match Acsl.parse types "f" ["result"] "/*@ ensures \\result > result; */" with
  | .ok sp => sp.result == "\\result" &&
      Clause.terms sp.ensures == [.binop .gt (.var "\\result") (.var "result")]
  | .error _ => false)

-- the clauses `loop invariant` of an annotation before a loop, read as conditions
#guard (match Acsl.parseInvariants "/*@ loop invariant 0 <= i;\n    loop invariant s == 2 * i; */" with
  | .ok ts => ts == [.binop .le (.int 0) (.var "i"),
      .binop .eq (.var "s") (.binop .mul (.int 2) (.var "i"))]
  | .error _ => false)

-- an annotation before a loop has only `loop invariant` clauses
#guard (Acsl.parseInvariants "/*@ requires i > 0; */").toOption.isNone

-- `x.b` is the field 1 of `x`, from the type of `x`
#guard reqs "/*@ requires x.b > 0; */" == [.binop .gt (.field (.var "x") 1) (.int 0)]
-- `point` has no field `c`, and `y` isn't a struct
#guard err "/*@ requires x.c > 0; */" == "`struct point` has no field `c`"
#guard err "/*@ requires y.a > 0; */" == "`y` isn't a struct: its type is `int`"
-- `z` has no type in the table
#guard err "/*@ requires z.a > 0; */" == "the type of `z` isn't known"
-- nested fields: `x.a` is an `int`
#guard err "/*@ requires x.a.b > 0; */" == "`x.a` isn't a struct: its type is `int`"
-- the error is at the `.` of the wrong field
#guard errAt "/*@ requires x.c > 0; */" == 14

-- the parser gives the field names as they are written, without types
#guard (Acsl.term <* ParseIt.endOfInput).parseString "x.c.d" matches
  .ok (.field (.field (.var "x") "c" 1) "d" 3)
