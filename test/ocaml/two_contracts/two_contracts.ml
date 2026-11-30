(* A function has only one contract: the second one is an error, not ignored. *)

let twice x = x * 2
(*@ r = twice x
    requires 0 <= x *)
(*@ r = twice x
    ensures r = 2 * x *)

let () = print_int (twice 3)
