(* `close` has a contract but no code. It calls `dist`, which calls `abs`, which has no
   contract. `diva ocaml verify --oracle ./llm.sh` asks the mock LLM `llm.sh` for the code
   of `close` (`synth`), then for the contract of `abs` (`spec`). *)
let abs x = if x < 0 then -x else x

let dist a b = abs (a - b)
(*@ r = dist a b
    requires -1000 <= a && a <= 1000 && -1000 <= b && b <= 1000
    ensures r >= 0 && (r = a - b || r = b - a) *)

(* whether `a` and `b` are at most `d` apart, by `dist` *)
let close a b d = assert false
(*@ r = close a b d
    requires -1000 <= a && a <= 1000 && -1000 <= b && b <= 1000
    ensures r = (a - b <= d && b - a <= d) *)

let () = print_int (if close 3 5 2 then 1 else 0)
