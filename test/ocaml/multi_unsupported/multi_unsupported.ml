(* `lib.ml` has a construct that DIVA doesn't support: the error shows the line of
   `lib.ml`. *)

let () = print_int (Lib.f ~x:1)
