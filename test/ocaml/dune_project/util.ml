(* The module `Util` of the executable `dune_project`. *)
let next x = x + 1
(*@ r = next x requires 0 <= x && x < 100 ensures r = x + 1 *)
