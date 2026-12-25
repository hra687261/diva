# Programs as S-expressions

The OCaml, Rust and Go frontends (`frontend/ocaml`, `frontend/rust`, `frontend/go`) print
the program as S-expressions. `Diva/Frontend/Sexp.lean` reads them.

## Items

```
PROGRAM ::= (program ITEM ...)
ITEM    ::= (let "f" EXPR [SPEC] [INFO])         let f = e
          | (letrec "f" "x" EXPR [SPEC] [INFO])  let rec f x = e
          | (letand "f" "x" EXPR [SPEC] [INFO])  let rec f x = e and ...: the next items
                                                 are the rest of the group, up to a `letrec`
          | (expr EXPR [INFO])                   ;; e
          | (types (START STOP "x" TYPE) ...)    the types of the parameters (`TypeHint`)
SPEC    ::= "(*@ ... *)" [START]                 the text of the contract (Gospel)
          | (contract "r" CLAUSE ...)            a contract whose result is named `r`
CLAUSE  ::= (requires START STOP TERM) | (ensures START STOP TERM)
          | (requires TERM)                      a `requires` that the frontend adds
TERM    ::= (int N) | (bool true|false) | (var "x") | (binop OP TERM TERM)
          | (and TERM TERM) | (or TERM TERM) | (not TERM)
          | (field I TERM)                       the field `I` of a record, from 0
          | (old TERM)                           the value of `TERM` before the call
          | (get A OFF I LEN)                    the element `OFF + I` of the array `A`, where
                                                 `0 <= I < LEN`
          | (alen TERM)                          the length of an array
          | (same A B)                           `A` and `B` are the same array, only in the
                                                 `requires` that the frontend adds
INFO    ::= (info FIELD ...)                     what the frontend knows about the item
FIELD   ::= (params TYPE ...) | (result TYPE)    the types of the parameters and the result
          | (joins "k" ...)                      functions that end the branches of an `if`
          | (loops ("l" TYPE ...) ...)           the loop functions, with their parameter types
          | (invariants ("l" TERM ...) ...)      the invariants of the loop `l`
          | (bareLoops START ...)                the start byte of each loop without invariant
          | (writes TERM ...)                    the arrays that the function may write
          | (facts TERM ...)                     what the types of the parameters say
```

- The `INFO` of a function gives the types of its parameters and of its result, which
  `prove` uses. A `SPEC` given as terms comes with an `INFO`.
- The text of a contract may start with spaces and newlines, so that its positions are
  those of the file.

## Expressions

Each `EXPR` is one constructor of `Expr`, with the bytes `START` to `STOP` of the source
that it comes from. Names are strings.

```
(int START STOP N)   (bool START STOP true|false)   (unit START STOP)   (nil START STOP)
(var START STOP "x")   (app START STOP F A)   (lam START STOP "x" B)
(letin START STOP "x" E1 E2)   (letrec START STOP "f" "x" B E2)
(letand START STOP "f" "x" B E2)   let rec f x = b and ..., where E2 is the rest of the group
(ite START STOP C T E)   (binop START STOP OP A B)   (cons START STOP A B)
(matchList START STOP S N "x" "xs" C)   (assert START STOP C)
(alloc START STOP N V)   (get START STOP A I)   (set START STOP A I V)   (len START STOP A)
(listlen START STOP L)
(ref START STOP V)   (deref START STOP R)   (assign START STOP R V)
(ctor START STOP "C" V)   (raise START STOP V)   (tryw START STOP A "k" H)
(ctorCase START STOP S "C" "x" H M)
(record START STOP E ...)   (field START STOP I E)   (setField START STOP I E V)
(overflow START STOP BITS [unsigned] E)
OP ::= add | sub | mul | div | mod | eq | ne | lt | le | gt | ge
```

- `alloc` and `ref` have no allocation site: `Resolve` numbers them.
- `record`: one `E` per field, in order. In `field` and `setField`, `I` is the index
  of the field, from 0.
- `overflow`: `E` computes an integer of `BITS` bits, signed unless `unsigned`. It is `E`
  followed by the check that its value fits (`Overflow.wrap`), unless the operation
  can't overflow (`Overflow.mayOverflow`), such as `mod`.
