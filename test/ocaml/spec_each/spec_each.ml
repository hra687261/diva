(* `quad` has a contract, and calls `inc` and `double`, which have none. `diva ocaml spec
   --oracle ./llm.sh` asks the mock LLM `llm.sh` for their contracts.
   The first contract of `inc` is rejected: no `x` meets its `requires`. Lean proves the
   second one, which DIVA keeps. Lean doesn't prove the contract of `double`, so `double`
   gets none, and Lean can't prove `quad`. *)
let inc x = x + 1

let double x = x + x

let quad x = double (double (inc x))
(*@ r = quad x
    requires 0 <= x && x <= 1000
    ensures r >= 4 *)

let () = print_int (quad 3)
