import Diva.Frontend.Resolve
import Diva.AbsInt.ItvSound
import Diva.AbsInt.Fact
import Diva.Verify.Prove

open Diva Diva.AbsInt

/-! Contracts with booleans and lists: the terms, the kind of each name, the facts, and
the Lean terms that `diva prove` writeMsgs. -/

-- the terms: `true`, `false`, `not`, `||`, and `length l` (also `List.length l`)
#guard (parseTerm "not b || length l >= 2").toOption ==
  some (.or (.not (.var "b")) (.binop .ge (.length (.var "l")) (.int 2)))
#guard (parseTerm "r = (List.length l = 0) && true").toOption ==
  some (.and (.binop .eq (.var "r") (.binop .eq (.length (.var "l")) (.int 0))) (.bool true))

/-- The kind of `x` in the clauses `s`. -/
private def kind (s : String) (x : String) : Option Kind :=
  (parseTerm s).toOption.map (kindOf [·] x)

-- the kind of a name comes from how the contract uses it
#guard kind "b || x = y" "b" == some .bool
#guard kind "b || x = y" "x" == some .int
#guard kind "r = not b" "r" == some .bool
#guard kind "r = (length l = 0)" "l" == some (.list none)
#guard kind "r = (length l = 0)" "r" == some .bool
#guard kind "x = y" "x" == some .int   -- nothing says otherwise: an integer

/-- The values of `v` that the fact `s` describes, printed. -/
private def fact (s : String) : String :=
  match (parseTerm s).toOption.map (ofFact (A := Itv)) with
  | some (.ok a) => toString a
  | some (.error e) => e.msg
  | none => "not a term"

-- facts about booleans and lists, for the hints of an LLM
#guard fact "v" == "true"
#guard fact "not v" == "false"
#guard fact "v = false" == "false"
#guard fact "length v > 0" == "list (length [1, +∞])"
#guard fact "length v >= 0" == "list"
#guard fact "length v = 2" == "list (length 2)"

/-- The Lean proposition that `diva prove` writes for the term `s`, where `b` is a
    boolean, `l` a list, and the other names integers. -/
private def lean (s : String) : String :=
  let kinds (x : Var) : Kind := if x.name == "b" then .bool else if x.name == "l" then .list none else .int
  match parseTerm s with
  -- each name gets the id 0: the names here are only printed
  | .ok t => Prove.propTerm kinds (fun _ => none) "μ" "μ" (t.mapM (m := Id) fun x => ⟨0, x⟩)
  | .error e => e.msg

#guard lean "b || x = y" == "((b₀ = true) ∨ (x₀ = y₀))"
#guard lean "r = not b" == "((r₀ = true) ↔ (¬ (b₀ = true)))"
#guard lean "length l >= 2" == "((Diva.Value.length l₀) ≥ 2)"

/-! The frontend checks the names of a contract (`Resolve.contract`). -/

/-- The error of the program `s`, or `""` if it is read. -/
private def err (s : String) : String :=
  match parse s with
  | .ok _ => ""
  | .error msg => msg

#guard err "let f x y = x\n(*@ r = f x y\n    ensures r = x *)" == ""
-- a name that isn't a parameter, or the result
#guard err "let f x y = x\n(*@ requires z > 0 *)" == "2:5: `z` isn't a parameter of `f`"
#guard err "let f x y = x\n(*@ ensures result = z *)" ==
  "2:5: `z` isn't a parameter of `f`, or `result`"
-- a name defined after `f` isn't known in its contract
#guard err "let f x = x\n(*@ requires y > 0 *)\nlet y = 3" == "2:5: `y` isn't a parameter of `f`"
-- the result is only in `ensures`
#guard err "let f x y = x\n(*@ r = f x y\n    requires r > 0 *)" ==
  "3:5: `r` can't be in a `requires`: the function hasn't run yet"
-- the header of the contract must match the function
#guard err "let f x y = x\n(*@ r = g x y *)" == "1:1: the contract after `f` is about `g`"
#guard err "let f x y = x\n(*@ r = f x x *)" ==
  "1:1: the contract of `f` uses the same name for two parameters"
#guard err "let f x y = x\n(*@ x = f x y *)" ==
  "1:1: the contract of `f` uses `x` for a parameter and for the result"

-- a list type gives the kind of its elements, and `int list` says that they are integers
#guard (Ty.list .int : Ty).kind? == some (.list (some .int))
#guard (Ty.list .any : Ty).kind? == some (.list none)
#guard Prove.listFacts "l" (some .int) == "(l.isProperList = true ∧ l.allInts = true)"
#guard Prove.listFacts "l" none == "l.isProperList = true"
