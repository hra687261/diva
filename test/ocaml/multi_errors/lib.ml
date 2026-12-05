(* The first file of `multi_errors.ml`: the module `Lib`. *)

let twice x = x + x
(*@ r = twice x requires 0 <= x && x < 10
    ensures r >= 0
    ensures r < 18 *)

let ratio n d = n / d
