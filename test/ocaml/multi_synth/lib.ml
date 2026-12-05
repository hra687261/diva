(* The first file of `multi_synth.ml`: the module `Lib`. `twice` has a contract but no
   code. *)

let twice x = assert false
(*@ r = twice x requires 0 <= x && x < 100 ensures r = 2 * x *)
