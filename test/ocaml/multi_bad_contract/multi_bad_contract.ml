(* `lib.ml` has a contract that doesn't parse: the error is in `lib.ml`. *)

let () = print_int (Lib.f 1)
