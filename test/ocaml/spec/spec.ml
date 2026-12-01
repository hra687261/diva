(* `quad` has a contract, and calls `double`, which has none. `diva ocaml spec --oracle
   ./llm.sh` asks the mock LLM `llm.sh` for the contract of `double`, which DIVA writes
   after `double`. *)
let double x = x + x

let quad x = double (double x)
(*@ r = quad x
    requires 0 <= x && x <= 1000
    ensures r >= 0 *)

let () = print_int (quad 3)
