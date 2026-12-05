(* Errors in two files: `twice 12` breaks the `requires` of `Lib.twice`, `twice` may not
   meet its second `ensures`, and `ratio` may divide by zero. *)

let () =
  let a = Lib.twice 12 in
  print_int (Lib.ratio a
               (a - 24))
