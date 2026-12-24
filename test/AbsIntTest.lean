import Diva.Frontend.Resolve
import Diva.AbsInt.ItvSound
import Diva.AbsInt.Aeval
import Diva.AbsInt.Infer
import Diva.AbsInt.MayFail

open Diva Diva.AbsInt

/-- The id of the first name of a program (`Var.firstId`): the ids below follow it. -/
private def n0 : Nat := Diva.Var.firstId

private def itv (lo hi : Int) : Itv := .range (.fin lo) (.fin hi)

/-- The free name `x` of the program `e`, if `e` uses it, with the values `[0, 10]`. -/
private def σx (e : Expr) : AEnv Itv :=
  (freeNames [] e).filterMap fun y =>
    if y.name == "x" then some (y, AVal.ofInt (itv 0 10)) else none

/-- The hints `H` of the program `e`. Each key is given by its text (`HintKey.text`). -/
private def keyed (e : Expr) (H : List (String × Itv)) : Hints Itv :=
  H.filterMap fun (k, i) => ((hintKeys e).find? (·.text == k)).map (·, Flat.ofInt i)

/-- Analyze `s` with `x ∈ [0, 10]`. -/
private def analyze (s : String) : Option String :=
  (Diva.parse s).toOption.map fun e => toString (aeval [] (σx e) e)

#guard analyze "x + 1"                         = some "[1, 11]"
#guard analyze "2 * x - 3"                     = some "[-3, 17]"
#guard analyze "let y = x * x in y + 1"        = some "[1, 101]"
#guard analyze "x / 2"                         = some "[0, 5]"
#guard analyze "x mod 3"                       = some "[0, 2]"
#guard analyze "(x + 20) mod 10"                = some "[0, 9]"    -- quotients 2 and 3
#guard analyze "(x + 22) mod 11"                = some "[0, 10]"   -- same quotient 2
#guard analyze "(0 - x - 22) mod 11"            = some "[-10, 0]"  -- same quotient, negative
#guard analyze "(x + 4294967296) mod 4294967296" = some "[0, 10]"  -- a cast that wraps
#guard analyze "if x < 5 then 0 else 100"      = some "[0, 100]"
#guard analyze "y"                             = some "⊤"         -- unknown variable
#guard analyze "let x = 7 in x"                = some "7"         -- shadowing
#guard analyze "(fun y -> y) 3"                = some "⊤"         -- no precondition on `y`

-- branch refinement: `x < 5` narrows `x` in each branch
#guard analyze "if x < 5 then x else 0"          = some "[0, 4]" -- join of both branches
#guard analyze "if x < 5 then 0 else x"          = some "[0, 10]"
#guard analyze "if x < 5 then 0 else x - 5"      = some "[0, 5]"
#guard analyze "if 3 <= x then x else 3"         = some "[3, 10]"
#guard analyze "if x > 7 then x else 7"          = some "[7, 10]"
#guard analyze "if x >= 7 then 0 else x"         = some "[0, 6]"
#guard analyze "if x < 20 then x else 100"       = some "[0, 10]"  -- else is dead
#guard analyze "if x > 10 then 1 else 2"         = some "2"        -- then is dead
-- a constant added to a side moves to the other side: `x + 1 < 5` is `x < 4`
#guard analyze "if x + 1 < 5 then x else 0"      = some "[0, 3]"
#guard analyze "if 1 + x < 5 then x else 0"      = some "[0, 3]"
#guard analyze "if x - 1 <= 5 then x else 0"     = some "[0, 6]"
#guard analyze "if 8 < x + 2 then x else 7"     = some "[7, 10]"
#guard analyze "if x < 0 - 5 + 9 then x else 0"  = some "[0, 3]"  -- `0 - 5 + 9` is `4`
#guard analyze "if x + x < 5 then x else 0"      = some "[0, 2]"  -- `2x <= 4` gives `x <= 2`
#guard analyze "if 3 <= x + x && x + x <= 9 then x else 3" = some "[2, 4]"  -- `x >= 2`
#guard analyze "let y = x in if y < x then y else 0" = some "0"  -- `y = x`: then is dead
#guard analyze "let y = 10 - x in if y < 3 then x else 8" = some "[8, 10]"  -- `x > 7`

-- other kinds of values
#guard analyze "true"                            = some "true"
#guard analyze "()"                              = some "()"
#guard analyze "[1; 2]"                          = some "non-empty list of [1, 2]"
#guard analyze "fun y -> y"                      = some "fun ⊤ -> ⊤"
#guard analyze "let rec f y = y in f"            = some "fun ⊤ -> ⊤"
#guard analyze "E 1"                             = some "ctor"
#guard analyze "x < 5"                           = some "bool"
#guard analyze "x < 20"                          = some "true"
#guard analyze "x = 3"                           = some "bool"
#guard analyze "if x < 5 then true else ()"      = some "true | ()"
#guard analyze "raise E"                         = some "⊥"        -- never gives a value
#guard analyze "if x > 20 then raise E else 1"   = some "1"
#guard analyze "if 1 then 2 else 3"              = some "⊥"        -- not a boolean: an error
#guard analyze "let b = x < 20 in if b then 1 else 2" = some "1"   -- `b` is surely true

-- `=` and `<>`: a boolean, and `=` narrows both sides in its `then` branch
#guard analyze "x = 20"                          = some "false"
#guard analyze "x <> 20"                         = some "true"
#guard analyze "true = true"                     = some "true"
#guard analyze "() = ()"                         = some "true"
#guard analyze "if x = 3 then x else 0"          = some "[0, 3]"
#guard analyze "if x = 3 then x + 1 else 4"      = some "4"
#guard analyze "if x <> 3 then 0 else x"         = some "[0, 3]"
#guard analyze "if x = 20 then 1 else 2"         = some "2"        -- then is dead
#guard analyze "let y = x in if y = 3 then y else 3" = some "3"

/-- Analyze `s` with `x ∈ [0, 10]` and the hints `H`. -/
private def analyseH (H : List (String × Itv)) (s : String) : Option String :=
  (Diva.parse s).toOption.map fun e =>
    toString (aeval (keyed e H) (σx e) e)

-- functions: a summary from the parameter's precondition
#guard analyseH [(s!"y#{n0}", itv 0 10)] "fun y -> y + 1"           = some "fun [0, 10] -> [1, 11]"
#guard analyseH [(s!"y#{n0}", itv 0 10)] "(fun y -> y + 1) x"       = some "[1, 11]"
#guard analyseH [(s!"y#{n0}", itv 0 10)] "let f = fun y -> y + 1 in f (f x)" = some "⊤"  -- `f x` ∉ [0, 10]
#guard analyseH [(s!"y#{n0}", itv 0 10)] "let f = fun y -> y + 1 in f 20"    = some "⊤"  -- 20 ∉ [0, 10]
#guard analyseH [(s!"y#{n0}", itv 0 20)] "let f = fun y -> y / 2 in f (f x)" = some "[0, 10]"

-- recursive functions: the claimed result (`$f`) is checked against the body
private def countdown := "let rec f y = if y <= 0 then 0 else f (y - 1) in f x"
#guard analyseH [(s!"y#{n0+1}", itv 0 10), (s!"$f#{n0}", itv 0 0)] countdown  = some "0"
#guard analyseH [(s!"y#{n0+1}", itv 0 10), (s!"$f#{n0}", itv 5 5)] countdown  = some "⊤"  -- wrong claim: dropped
#guard analyseH [(s!"y#{n0+1}", itv 0 10)] countdown                    = some "⊤"  -- no claim

-- mutually recursive functions: each body is checked against the claimed results of all
-- the functions of the group
private def pingPong :=
  "let rec f y = if y <= 0 then 0 else g (y - 1) and g z = if z <= 0 then 0 else f (z - 1) in f x"
#guard analyseH [(s!"y#{n0+2}", itv 0 10), (s!"z#{n0+3}", itv 0 9), (s!"$f#{n0}", itv 0 0), (s!"$g#{n0+1}", itv 0 0)]
  pingPong = some "0"
-- a wrong claim on `g`: the claims of the group are dropped
#guard analyseH [(s!"y#{n0+2}", itv 0 10), (s!"z#{n0+3}", itv 0 9), (s!"$f#{n0}", itv 0 0), (s!"$g#{n0+1}", itv 5 5)]
  pingPong = some "⊤"

/-! ## Inferred hints -/

/-- The hints inferred for `s`, with `x ∈ [0, 10]`. -/
private def hintsOf (s : String) : Option String :=
  (Diva.parse s).toOption.map fun e =>
    toString ((inferHints (σx e) e).map fun (k, a) => s!"{k}: {a}")

/-- Analyze `s` with the hints inferred for it. -/
private def analyseI (s : String) : Option String :=
  (Diva.parse s).toOption.map fun e => toString (aeval (inferHints (σx e) e) (σx e) e)

-- preconditions: the join of the arguments, for a function called once
#guard hintsOf "let f = fun y -> y + 1 in f x"          = some s!"[y#{n0}: [0, 10]]"
#guard analyseI "let f = fun y -> y + 1 in f x"         = some "[1, 11]"
-- a function that isn't recursive gets one precondition per context: the argument of each
-- call. The inner call `f x` has `y` in `[0, 10]`, the outer one in `[0, 5]`.
#guard hintsOf "let f = fun y -> y / 2 in f (f x)"      = some s!"[y#{n0}: [0, 5], y#{n0}: [0, 10]]"
#guard analyseI "let f = fun y -> y / 2 in f (f x)"     = some "[0, 2]"
#guard hintsOf "let f = fun y -> y + 1 in f (f x)"      = some s!"[y#{n0}: [0, 10], y#{n0}: [1, 11]]"
#guard analyseI "let f = fun y -> y + 1 in f (f x)"     = some "[2, 12]"
-- a recursive function gets one precondition, which covers the argument `y + 1` of its call
#guard hintsOf "let rec f y = if y < 5 then f (y + 1) else y in f x" = some s!"[y#{n0+1}: [0, 10], $f#{n0}: [5, 10]]"
-- a function reached through another variable
#guard analyseI "let g = fun y -> y in let h = g in h 3" = some "3"
-- a parameter that no call reaches: no value (the body never runs)
#guard hintsOf "fun y -> y"                             = some s!"[y#{n0}: ⊥]"

-- recursive functions: the precondition covers the recursive calls too
#guard hintsOf countdown                                = some s!"[y#{n0+1}: [0, 10], $f#{n0}: 0]"
#guard analyseI countdown                               = some "0"
private def count := "let rec f y = if y <= 0 then 0 else 1 + f (y - 1) in f x"
#guard hintsOf count                                    = some s!"[y#{n0+1}: [0, 10], $f#{n0}: [0, +∞]]"
#guard analyseI count                                   = some "[0, +∞]"
-- widening stops at a constant of the program: `y` stays in [0, 100], 100 is in the test
#guard hintsOf "let rec f y = if y < 100 then f (y + 1) else y in f 0" =
  some s!"[y#{n0+1}: [0, 100], $f#{n0}: 100]"
-- the inference ends on a list that nests one level deeper at each call
#guard hintsOf "let rec f y = if x < 3 then f [y] else 0 in f 1" =
  some s!"[y#{n0+1}: 1 | list of 1 | list (length [1, +∞]) (length [1, +∞]), $f#{n0}: 0]"
-- never returns
#guard analyseI "let rec f y = f y in f x"              = some "⊥"
-- mutually recursive functions: the hints of both functions of the group
#guard hintsOf pingPong = some s!"[y#{n0+2}: [0, 10], $f#{n0}: 0, z#{n0+3}: [0, 9], $g#{n0+1}: 0]"
#guard analyseI pingPong = some "0"
-- two parameters named `y` get a hint each
private def twoY := "let f = fun y -> y + 1 in let g = fun y -> if y then 1 else 2 in f 3 + g true"
#guard hintsOf twoY  = some s!"[y#{n0}: 3, y#{n0+2}: true]"
#guard analyseI twoY = some "5"

/-! ## Possible errors -/

/-- Whether `s` may fail, with `x ∈ [0, 10]`. -/
private def mayFailS (s : String) : Option Bool :=
  (Diva.parse s).toOption.map fun e => mayFail ([] : Hints Itv) (σx e) e

#guard mayFailS "x + 1"                           = some false
#guard mayFailS "10 / x"                          = some true   -- `x` may be `0`
#guard mayFailS "10 / (x + 1)"                    = some false
#guard mayFailS "if x > 0 then 10 / x else 0"     = some false  -- `x` is narrowed
#guard mayFailS "if x < 5 then 10 / x else 0"     = some true
#guard mayFailS "x"                               = some false  -- bound
#guard mayFailS "y"                               = some true   -- unbound
#guard mayFailS "1 + true"                        = some true   -- type error
#guard mayFailS "x = 3"                           = some false
#guard mayFailS "x = true"                        = some true
#guard mayFailS "assert (x < 20)"                 = some false
#guard mayFailS "assert (x < 5)"                  = some true
#guard mayFailS "if 1 then 2 else 3"              = some true
#guard mayFailS "if x > 20 then 1 / 0 else 1"     = some false  -- dead branch
#guard mayFailS "let y = x - 1 in 10 / y"         = some true   -- `y` may be `0`
#guard mayFailS "x :: [1]"                        = some false
#guard mayFailS "x :: 1"                          = some true
#guard mayFailS "raise E"                         = some true
#guard mayFailS "let rec f y = f y in x"          = some false
#guard mayFailS "(fun y -> y) 1"                  = some false
-- with no hint, a parameter may be anything: `10 / y` may fail
#guard mayFailS "(fun y -> 10 / y) 1"             = some true

/-- Whether `s` may fail, with `x ∈ [0, 10]` and the hints `H`. -/
private def mayFailH (H : List (String × Itv)) (s : String) : Option Bool :=
  (Diva.parse s).toOption.map fun e => mayFail (keyed e H) (σx e) e

/-- Whether `s` may fail, with `x ∈ [0, 10]` and the hints inferred for it. -/
private def mayFailI (s : String) : Option Bool :=
  (Diva.parse s).toOption.map fun e => mayFail (inferHints (σx e) e) (σx e) e

-- calls: they fail only if the body may, for an argument in the precondition
#guard mayFailH [(s!"y#{n0}", itv 1 11)] "(fun y -> 10 / y) (x + 1)"           = some false
#guard mayFailH [(s!"y#{n0}", itv 1 10)] "(fun y -> 10 / y) x"                 = some true  -- `x` ∉ [1, 10]
#guard mayFailH [(s!"y#{n0}", itv 0 10)] "(fun y -> 10 / y) (x + 1)"           = some true  -- the body may fail
#guard mayFailH [(s!"y#{n0}", itv 1 10)] "let f = fun y -> 10 / y in f 3 + f 5" = some false
-- several preconditions for `y`: one summary each. A call uses the first one that contains
-- its argument.
private def twoCalls := "let f = fun y -> 10 / y in f (0 - 1) + f 1"
#guard mayFailH [(s!"y#{n0}", itv (-1) 1)] twoCalls                       = some true  -- `y` may be `0`
#guard mayFailH [(s!"y#{n0}", itv (-1) (-1)), (s!"y#{n0}", itv 1 1)] twoCalls = some false
-- no precondition contains `0`
private def zeroCall := "let f = fun y -> 10 / y in f 0"
#guard mayFailH [(s!"y#{n0}", itv (-1) (-1)), (s!"y#{n0}", itv 1 1)] zeroCall = some true
-- each call gets the result of its own summary: `f 10 - 1` is `9`, never `0`
private def resultCalls := "let f = fun y -> y in 10 / (f 10 - 1) + f 0"
#guard mayFailH [(s!"y#{n0}", itv 0 0), (s!"y#{n0}", itv 10 10)] resultCalls = some false
#guard mayFailH [(s!"y#{n0}", itv 0 10)] resultCalls                     = some true
#guard mayFailS "1 2"                                                     = some true  -- not a function
-- recursive functions: the body is checked assuming the recursive calls don't fail
#guard mayFailH [(s!"y#{n0+1}", itv 0 10), (s!"$f#{n0}", itv 0 0)] countdown = some false

private def divRec :=
  "let rec f y = if y <= 0 then 0 else (let z = 10 / y in f (y - 1)) in f x"
#guard mayFailH [(s!"y#{n0+1}", itv 0 10), (s!"$f#{n0}", itv 0 0)] divRec    = some false

private def divDown :=
  "let rec f y = if y < 0 then 0 else (let z = 10 / y in f (y - 1)) in f x"
#guard mayFailH [(s!"y#{n0+1}", itv 0 10), (s!"$f#{n0}", itv 0 0)] divDown   = some true
-- `y` may be `0` with inferred hints

#guard mayFailI countdown                                       = some false
#guard mayFailI "let f = fun y -> 10 / y in f (x + 1)"          = some false


/-! ## Curried functions -/

private def ab : List (String × Itv) := [(s!"a#{n0}", itv 0 10), (s!"b#{n0+1}", itv 0 5)]

-- `fun a b -> e` gets one summary, with a precondition per parameter
#guard analyseH ab "fun a b -> a + b"                         = some "fun [0, 10] -> [0, 5] -> [0, 15]"
#guard analyseH ab "let f a b = a + b in f x 2"               = some "[0, 15]"

-- `f 1` gives the summary of the other parameter
#guard analyseH ab "let f a b = a + b in let g = f 1 in g 2"  = some "[0, 15]"
#guard mayFailH [(s!"a#{n0}", itv 0 10), (s!"b#{n0+1}", itv 1 5)] "let f a b = a / b in f x 2" = some false
#guard mayFailH ab "let f a b = a / b in f x 2"               = some true   -- `b` may be `0`
#guard mayFailH ab "let f a b = a / b in f x"                 = some false  -- only builds a closure

-- with inferred hints: each argument is a claim on its own parameter
#guard hintsOf "let f a b = a + b in f x 2"                   = some s!"[a#{n0}: [0, 10], b#{n0+1}: 2]"
#guard analyseI "let f a b = a + b in f x 2"                  = some "[2, 12]"
#guard analyseI "let f a b c = a + b + c in f 1 2 3"          = some "6"
#guard mayFailI "let f a b c = a / (b + c) in f 1 2 3"        = some false

-- a recursive function of two parameters
private def countAcc := "let rec f n acc = if n <= 0 then acc else f (n - 1) (acc + 1) in f x 0"
#guard hintsOf countAcc  = some s!"[n#{n0+1}: [0, 10], $f#{n0}: [0, +∞], acc#{n0+2}: [0, +∞]]"
#guard analyseI countAcc = some "[0, +∞]"
#guard mayFailI countAcc = some false
-- lists: described by their elements
#guard analyze "[]"                                   = some "list of ⊥"
#guard analyze "x :: [3]"                             = some "non-empty list of [0, 10]"
#guard analyze "if x < 5 then [1] else [2]"           = some "non-empty list of [1, 2]"
#guard analyze "match [x; 3] with [] -> 0 | h :: t -> h + 1" = some "[1, 11]"  -- never `[]`
#guard analyze "match [x] with [] -> [] | h :: t -> t"       = some "list of [0, 10]"
#guard analyze "match y with [] -> 0 | h :: t -> h"          = some "⊤"  -- `y` unknown
#guard analyze "match [] with [] -> 0 | h :: t -> h"         = some "0"  -- always `[]`
#guard analyze "match (if x < 5 then [] else [x]) with [] -> 0 | h :: t -> h" = some "[0, 10]"
-- the inference looks inside `match`
#guard analyseI "let f = fun y -> y + 1 in match [x] with [] -> 0 | h :: t -> f h"
  = some "[1, 11]"
-- `match` fails only through a branch that can be taken, or if it is not on a list
#guard mayFailS "match [x] with [] -> 1 / 0 | h :: t -> h"       = some false  -- never `[]`
#guard mayFailS "match [x] with [] -> 0 | h :: t -> 10 / h"      = some true   -- `h` may be `0`
#guard mayFailS "match [x + 1] with [] -> 0 | h :: t -> 10 / h"  = some false
#guard mayFailS "match [] with [] -> 0 | h :: t -> 1 / 0"        = some false  -- always `[]`
#guard mayFailS "match 1 with [] -> 0 | h :: t -> h"             = some true   -- not a list

/-! ## Safety, checked by the kernel -/

-- `safe` turns the checker's answer into a theorem about every run of the program
example {μ μ' : Store} {k : Err} :
    ¬ Eval [] μ (.binop .div (.int 10) (.binop .add (.int 1) (.int 1))) (.err k) μ' :=
  safe (H := ([] : Hints Itv)) (rels := true) (by decide)

-- mutually recursive functions share one flag "may fail": only `g` divides, by `z`, which
-- may be `0`, but the call of `f` may fail too
#guard mayFailI pingPong = some false
#guard mayFailI
  "let rec f y = if y <= 0 then 0 else g (y - 1) and g z = 10 / z + f (z - 1) in f x" = some true
-- defining the group doesn't fail
#guard mayFailI
  "let rec f y = if y <= 0 then 0 else g (y - 1) and g z = 10 / z + f (z - 1) in 0" = some false

/-! ## Records: one expression per field -/

private def xV : Var := ⟨0, "x"⟩
private def yV : Var := ⟨1, "y"⟩
private def fV : Var := ⟨2, "f"⟩
/-- The value of `e`, with `x ∈ [0, 10]`. -/
private def analyzeE (e : Expr) : String := toString (aeval ([] : Hints Itv) (σx e) e)
/-- Whether `e` may fail, with `x ∈ [0, 10]` and the hints inferred for it. -/
private def mayFailE (e : Expr) : Bool := mayFail (inferHints (σx e) e) (σx e) e

-- the same pair in another form joins (`orient`): `x - y ∈ [-5, -1]` or `y - x ∈ [2, 3]` is
-- `x - y ∈ [-5, -1]`, and with `(-y) - (-x) ∈ [0, 4]` it is `x - y ∈ [-5, 4]`
private def joinD (g : Diff Node Itv) : Option String :=
  (Relation.join (⟨.var xV, .var yV, itv (-5) (-1)⟩ : Diff Node Itv) g).map (toString ·.d)
#guard joinD ⟨.var yV, .var xV, itv 2 3⟩ == some "[-5, -1]"
#guard joinD ⟨(Signed.var yV).neg, (Signed.var xV).neg, itv 0 4⟩ == some "[-5, 4]"

-- each field has its own value
#guard analyzeE (.record [.var xV, .int 1])                      == "{[0, 10]; 1}"
#guard analyzeE (.field (.record [.var xV, .int 1]) 0)           == "[0, 10]"
-- a record fails only if one of its fields may fail
#guard mayFailE (.record [])                                     == false
#guard mayFailE (.record [.int 1, .binop .div (.int 10) (.binop .add (.var xV) (.int 1))]) == false
#guard mayFailE (.record [.binop .div (.int 10) (.var xV), .int 1]) == true   -- `x` may be `0`
-- a call in a field gives the hint of the parameter `y`: `f (x + 1)` doesn't fail
#guard mayFailE (.letin fV (.lam yV (.binop .div (.int 10) (.var yV)))
  (.record [.app (.var fV) (.binop .add (.var xV) (.int 1))]))   == false

/-! ## Facts of the state -/

-- `let y = x + 1 in match [x] with [] -> () | y :: f -> assert (y = x + 1)`, with the
-- same `y` bound twice, as a name that DIVA reserves may be: the fact `y = x + 1` is about
-- the older `y`, so it doesn't prove the `assert`
#guard mayFailE (.letin yV (.binop .add (.var xV) (.int 1))
  (.matchList (.cons (.var xV) .nil) .unit yV fV
    (.assert (.binop .eq (.var yV) (.binop .add (.var xV) (.int 1)))))) == true
