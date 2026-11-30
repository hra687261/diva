(* A contract comes just after its function. One before it, as in C, or inside its body,
   is an error, not ignored. *)

(*@ r = twice x
    requires 0 <= x *)
let twice x = x * 2

let () = print_int (twice 3)
