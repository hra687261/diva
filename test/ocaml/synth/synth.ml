(* `max` has a contract but no code. `diva ocaml synth --oracle ./llm.sh` asks the mock
   LLM `llm.sh` for the code, which DIVA writes in place of `assert false`. *)
let max a b = assert false
(*@ r = max a b
    ensures r >= a && r >= b && (r = a || r = b) *)

let () = print_int (max 3 4)
