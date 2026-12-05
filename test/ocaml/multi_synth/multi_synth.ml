(* `synth` on a program of two files: the mock LLM `llm.sh` writes the code of
   `Lib.twice`, and DIVA puts it in `lib.ml`. *)

let () = print_int (Lib.twice 4)
