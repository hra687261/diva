(* `Util` is the module `Util` of the same library. *)
let twice x = Util.next (Util.next x)
(*@ r = twice x requires 0 <= x && x < 50 ensures r = x + 2 *)
