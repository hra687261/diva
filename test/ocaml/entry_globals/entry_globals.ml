(* `--entry` gives new refs and arrays, not the program's own, and its message says so. *)

let g = ref 1

(* [f_ref g] divides by zero, which the message excludes *)
let f_ref r =
  r := 0;
  10 / !g

let h = [| 1; 1 |]

(* [f_arr h 0] divides by zero, which the message excludes *)
let f_arr (a : int array) i =
  if 0 <= i && i < Array.length a then a.(i) <- 0;
  10 / h.(0)

let () = print_int (f_ref (ref 1) + f_arr [| 1 |] 0)
