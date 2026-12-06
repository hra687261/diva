(* The interface of `mli.ml`, with the contracts of its functions. *)
val inc : int -> int
(*@ r = inc x
    requires 0 <= x && x < 100
    ensures r = x + 1 *)

val twice : int -> int
(*@ r = twice x
    requires 0 <= x && x < 50
    ensures r = x + 2 *)
