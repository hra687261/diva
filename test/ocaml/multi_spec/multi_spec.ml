(* `spec` on a program of two files: `next` calls `Lib.inc`, which has no contract. The
   mock LLM `llm.sh` writes it, and DIVA puts it in `lib.ml`. *)

let next x = Lib.inc x
(*@ r = next x requires 0 <= x && x < 100 ensures r = x + 1 *)

let () = print_int (next 3)
