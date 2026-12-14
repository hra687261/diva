import Diva.Frontend.Resolve

/-- The id of the first name of a program (`Var.firstId`): the ids below follow it. -/
private def n0 : Nat := Diva.Var.firstId

/-- Parse `s` and render its tree, or `none` on a parse error. -/
private def parseStr (s : String) : Option String :=
  (Diva.parse s).toOption.map toString

/-- Parse `s` and render its tree, with the id of each name after `#` (`Var.text`). -/
private def resolved (s : String) : Option String :=
  (Diva.parse s).toOption.map (@Diva.ppExpr Diva.Var ⟨Diva.Var.text⟩)

#guard parseStr "1 + 2 * 3 - 4"       = some "((1 + (2 * 3)) - 4)"
#guard parseStr "(1 + 2) * 3"         = some "((1 + 2) * 3)"
#guard parseStr "a - b - c"           = some "((a - b) - c)"
#guard parseStr "a = b"               = some "(a = b)"
#guard parseStr "f x y"               = some "((f x) y)"
#guard parseStr "let x = 40 in x + 2" = some "(let x = 40 in (x + 2))"
#guard parseStr "fun x -> x + 1"      = some "(fun x -> (x + 1))"
#guard parseStr "if a then b else c"  = some "(if a then b else c)"
#guard parseStr "if a then b"         = some "(if a then b else ())"
#guard parseStr "if a then b; c"      = some "(let _ = (if a then b else ()) in c)"
#guard parseStr "a = b = c"           = none

-- comparisons
#guard parseStr "a <= b"              = some "(a <= b)"
#guard parseStr "a <> b"              = some "(a <> b)"
#guard parseStr "a + 1 >= b * 2"      = some "((a + 1) >= (b * 2))"

-- unary minus binds tighter than `*`, looser than application
#guard parseStr "-3"                  = some "(0 - 3)"
#guard parseStr "-x * y"              = some "((0 - x) * y)"
#guard parseStr "-f x"                = some "(0 - (f x))"
#guard parseStr "a - -b"              = some "(a - (0 - b))"

-- `/` and `mod` sit with `*`
#guard parseStr "a + b / c mod d"     = some "(a + ((b / c) mod d))"

-- unit and assert
#guard parseStr "()"                  = some "()"
#guard parseStr "assert x"            = some "(assert x)"

-- `let rec`, with the parameter before `=` or as a `fun`
#guard parseStr "let rec f x = f x in f" = some "(let rec f x = (f x) in f)"
#guard parseStr "let rec f = fun x -> x in f" = some "(let rec f x = x in f)"
#guard parseStr "let rec f = 1 in f"  = none
-- `let rec ... and ...`: mutually recursive functions
#guard parseStr "let rec f x = g x and g y = f y in f 1" =
  some "(let rec f x = (g x) and g y = (f y) in (f 1))"
#guard parseStr "let rec f x = g x and g = fun y -> f y and h z = z in h" =
  some "(let rec f x = (g x) and g y = (f y) and h z = z in h)"
-- `and` comes only after `let rec`
#guard parseStr "let f x = 1 and g y = 2 in f" = none
-- top-level `let rec ... and ...`: one group, as in an expression
#guard parseStr "let rec f x = g x and g y = f y\n;; f 1" =
  some "(let rec f x = (g x) and g y = (f y) in (f 1))"
-- each function of a top-level group may have a contract
#guard parseStr "let rec f x = g x (*@ requires x >= 0 *) and g y = f y (*@ requires y >= 0 *)\n;; f 1" =
  some ("(let rec f x = (let %requires = (assert (x >= 0)) in (g x)) " ++
    "and g y = (let %requires = (assert (y >= 0)) in (f y)) in (f 1))")

-- sugar
#guard parseStr "fun x y -> x"        = some "(fun x -> (fun y -> x))"
#guard parseStr "let f x y = x in f"  = some "(let f = (fun x -> (fun y -> x)) in f)"
#guard parseStr "a && b"              = some "(if a then b else false)"
#guard parseStr "a || b"              = some "(if a then true else b)"
#guard parseStr "a || b && c"         = some "(if a then true else (if b then c else false))"
#guard parseStr "not a"               = some "(if a then false else true)"
#guard parseStr "a; b"                = some "(let _ = a in b)"
#guard parseStr "let _ = a in b"      = some "(let _ = a in b)"
#guard parseStr "fun _ -> 1"          = some "(fun _ -> 1)"
#guard parseStr "1; _"                = none  -- `_` binds but can't be used

-- lists: `::` is right-associative and looser than `+`
#guard parseStr "[]"                  = some "[]"
#guard parseStr "a :: b :: []"        = some "(a :: (b :: []))"
#guard parseStr "[a; b]"              = some "(a :: (b :: []))"
#guard parseStr "[a; b;]"             = some "(a :: (b :: []))"
#guard parseStr "[f x; a + 1]"        = some "((f x) :: ((a + 1) :: []))"
#guard parseStr "a + 1 :: l"          = some "((a + 1) :: l)"
#guard parseStr "match l with [] -> 0 | x :: xs -> x" =
  some "(match l with [] -> 0 | x :: xs -> x)"

-- top-level declarations: nested `let`s ending in the last item
#guard parseStr "let x = 1 let y = 2 ;; x + y" =
  some "(let x = 1 in (let y = 2 in (x + y)))"
#guard parseStr "let x = 1"           = some "(let x = 1 in x)"
#guard parseStr "a ;; b"              = some "(let _ = a in b)"
#guard parseStr ""                    = some "()"
-- `;;` is required before an expression that follows a declaration
#guard parseStr "let x = 1 if x = 1 then 2 else 3" = none
#guard parseStr "let x = 1 ;; if x = 1 then 2 else 3" =
  some "(let x = 1 in (if (x = 1) then 2 else 3))"

-- array reads bind like atoms
#guard parseStr "Array.make 3 0"      = some "(Array.make 3 0)"
#guard parseStr "Array.length a + 1"  = some "((Array.length a) + 1)"
#guard parseStr "f a.(1)"             = some "(f a.(1))"
#guard parseStr "a.(i).(j)"           = some "a.(i).(j)"

-- `<-` is looser than `||`
#guard parseStr "a.(i + 1) <- v"      = some "(a.((i + 1)) <- v)"
#guard parseStr "a.(1) <- 1; b"       = some "(let _ = (a.(1) <- 1) in b)"
#guard parseStr "a.(i) < -1"          = some "(a.(i) < (0 - 1))"

-- refs
#guard parseStr "ref 0"               = some "(ref 0)"
#guard parseStr "!r + 1"              = some "(!r + 1)"
#guard parseStr "r := !r + 1; !r"     = some "(let _ = (r := (!r + 1)) in !r)"
#guard parseStr "incr r"              = some "(r := (!r + 1))"
#guard parseStr "f !r"                = some "(f !r)"

-- loops desugar to recursive functions whose names (`%for`) users cannot write
#guard parseStr "for i = 1 to n do f i done" =
  some "(let %lo = 1 in (let %hi = n in (let rec %for i = (if (i <= %hi) then (let _ = (f i) in (%for (i + 1))) else ()) in (%for %lo))))"
#guard parseStr "while c do f () done" =
  some "(let rec %while _ = (if c then (let _ = (f ()) in (%while ())) else ()) in (%while ()))"
#guard parseStr "__for"               = some "__for"

-- allocation sites are numbered in source order
#guard match Diva.parse "let r = ref 0 in let a = Array.make 2 r in Array.make 1 a" with
  | .ok (.letin _ (.ref 0 _) (.letin _ (.alloc 1 _ _) (.alloc 2 _ _))) => true
  | _ => false

-- exceptions: capitalised names are constructors, not variables
#guard parseStr "E"                   = some "E"
#guard parseStr "E ()"                = some "E"
#guard parseStr "E x + 1"             = some "((E x) + 1)"
#guard parseStr "raise E 1"           = some "(raise (E 1))"
#guard parseStr "f E"                 = some "(f E)"
#guard parseStr "let E = 1 in E"      = none

-- `try` desugars to catching `%exn` and testing its constructor
#guard parseStr "try a with E x -> b | _ -> c" =
  some "(try a with %exn -> (match %exn with E x -> b | _ -> (let _ = %exn in c)))"
#guard parseStr "try a with | E -> b" =
  some "(try a with %exn -> (match %exn with E _ -> b | _ -> (raise %exn)))"

-- every name gets an id of its own
#guard resolved "(fun y -> y) (fun y -> y)" = some s!"((fun y#{n0} -> y#{n0}) (fun y#{n0+1} -> y#{n0+1}))"
#guard resolved "fun y -> fun y -> y" = some s!"(fun y#{n0} -> (fun y#{n0+1} -> y#{n0+1}))"
-- a constructor gets one id for all its uses: `E` has the same id in `raise` and in the handler
#guard resolved "try raise (E 1) with E x -> x | F -> 0" = some (s!"(try (raise (E#{n0} 1)) with " ++
  s!"%exn#{n0+1} -> (match %exn#{n0+1} with E#{n0} x#{n0+2} -> x#{n0+2} | _ -> (match %exn#{n0+1} with F#{n0+4} _#{n0+3} -> 0 | " ++
  s!"_ -> (raise %exn#{n0+1}))))")
#guard resolved "let rec f y = f y in let rec f y = f (y + 1) in f 0" =
  some s!"(let rec f#{n0} y#{n0+1} = (f#{n0} y#{n0+1}) in (let rec f#{n0+2} y#{n0+3} = (f#{n0+2} (y#{n0+3} + 1)) in (f#{n0+2} 0)))"
#guard resolved "let y = 1 in fun y -> y" = some s!"(let y#{n0} = 1 in (fun y#{n0+1} -> y#{n0+1}))"
-- a free name gets an id too
#guard resolved "x + x" = some s!"(x#{n0} + x#{n0})"

-- comments `(* ... *)`, anywhere whitespace may be. They don't nest.
#guard parseStr "(* a *) 1 + (* b * c *) 2 (* end *)" = some "(1 + 2)"
#guard parseStr "let x = 1 (* one *)\n;; x"            = some "(let x = 1 in x)"
#guard parseStr "1 (* unterminated"                     = none

-- in `let rec ... and ...`, each body sees every function of the group
#guard resolved "let rec f x = g x and g y = f y in g 0" =
  some s!"(let rec f#{n0} x#{n0+2} = (g#{n0+1} x#{n0+2}) and g#{n0+1} y#{n0+3} = (f#{n0} y#{n0+3}) in (g#{n0+1} 0))"

-- records: `{a; b}`, the field `r.i` from 0, and `{r with i = v}`. They print the same.
#guard parseStr "{1; 2}"                 = some "{1; 2}"
#guard parseStr "{}"                     = some "{}"
#guard parseStr "r.0 + r.1"              = some "(r.0 + r.1)"
#guard parseStr "r.0.1"                  = some "r.0.1"
#guard parseStr "a.(0).1"                = some "a.(0).1"
#guard parseStr "{r with 1 = x + 1}"     = some "{r with 1 = (x + 1)}"
