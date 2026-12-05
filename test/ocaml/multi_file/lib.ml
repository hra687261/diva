(* The first file of the program `multi_file.ml`: the module `Lib`. *)

let total = ref 0

let next x = x + 1
(*@ r = next x requires 0 <= x && x < 100 ensures r = x + 1 *)

(* `add` uses `total` and `next` of this file *)
let add x =
  total := !total + next x;
  !total
