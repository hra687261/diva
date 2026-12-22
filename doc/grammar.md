# The grammar of DIVA's language

The comment after each rule says which commands support it:

- `run`: `diva run` runs the program. It supports the whole grammar.
- `analyze`: `diva analyze` and `diva cert` analyze the program. For a rule without
  `analyze`, they say that the program may fail.
- `prove`: `diva prove`, `diva spec` and `diva synth` prove the contracts. A
  function with a contract can use only the rules marked `prove`. The functions that
  it calls without a contract get the empty contract: `diva prove` proves that they
  don't fail, and nothing about their result.

## Programs

```
program ::= item item ...
item    ::= let x = e                     -- run, analyze, prove (after the functions with a contract)
          | let f x ... = e contract?     -- run, analyze, prove
          | let rec f x ... = e contract? -- run, analyze, prove
          | ;; e                          -- run, analyze, prove (after the functions with a contract)
```

`let f x y = e` is `let f = fun x -> fun y -> e`.

## Expressions

```
e ::= n                              -- an integer: run, analyze, prove
    | true | false | ()              -- run, analyze, prove
    | x                              -- a name: run, analyze, prove
    | - e                            -- `0 - e`: run, analyze, prove
    | e op e                         -- op: + - * / mod land lor lxor lsl asr = <> < <= > >=: run, analyze, prove
    | e && e | e || e | not e        -- run, analyze, prove
    | if e then e else e             -- run, analyze, prove
    | if e then e                    -- `else ()`: run, analyze, prove
    | let x = e in e                 -- run, analyze, prove
    | assert e                       -- run, analyze, prove
    | e e                            -- a call: run, analyze, prove
    | e; e                           -- `let _ = e in e`: run, analyze, prove
    | fun x ... -> e                 -- run, analyze
    | let f x ... = e in e           -- run, analyze
    | let rec f x ... = e in e       -- run, analyze
    | let rec f x ... = e and g y ... = e in e
                                     -- functions that call each other: run
    | [] | e :: e | [e; ...]         -- lists: run, analyze
    | match e with [] -> e | x :: xs -> e
                                     -- run, analyze
    | E | E e                        -- an exception: run, analyze
    | raise e                        -- run
    | try e with E x -> e | F -> e | k -> e
                                     -- run
    | Array.make e e                 -- a new array, with its length and its value: run
    | e.(e) | e.(e) <- e             -- read and write an array: run
    | Array.length e                 -- run
    | List.length e                  -- the number of elements of a list: run, analyze, prove
    | {e; ...} | {}                  -- a record, with its fields: run, prove
    | e.i                            -- the field `i` of a record, from 0: run, prove
    | {e with i = e}                 -- a copy of a record, with the field `i` replaced: run, prove
    | ref e | !e | e := e            -- refs: run
    | incr e | decr e                -- `e := !e + 1`, `e := !e - 1`: run
    | for x = e to e do e done       -- a recursive function: run, analyze
    | while e do e done              -- a recursive function: run, analyze
```

Integers have no bounds.

## Contracts

A contract is a comment after a function `f`, here with the parameters `x` and `y`:

```
contract ::= (*@ r = f x y
                 requires t
                 ensures t *)
t ::= n | x | y | r                  -- an integer, a parameter, the result
    | t op t                         -- op: + - * = <> < <= > >=
    | t && t
    | old t                          -- in `ensures`: the value of `t` before the call
```

- `requires` can use only the parameters. `ensures` can use the parameters and the
  result `r`.
- There can be several `requires` and several `ensures`, or none.
- `requires` is checked at run time, once the function has all its arguments: a call
  that breaks it fails, as an `assert` does. `ensures` isn't checked at run time.
- `old t` reads the global variables of `t` before the call. A loop invariant can't use
  it.
- Without the header `r = f x y`, the parameters have the names of the code, and the
  result is `result`.
- In `diva prove`, the parameters and the result are integers.
- A function with a contract can be called only with all its arguments: `f a b`.
