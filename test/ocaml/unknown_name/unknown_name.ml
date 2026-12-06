(* A contract may name only the parameters of its function, and its result. The error
   names `y`, and `^` underlines its clause. *)

let f x = x
(*@ r = f x
    requires x >= 0
    ensures r > y + zz *)

let () = print_int (f 1)
