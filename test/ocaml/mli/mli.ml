(* The contracts of `inc` and `twice` are in `mli.mli`, after their `val`. DIVA reads the
   `.mli` file next to the `.ml` file. *)
let inc x = x + 1

let twice x = inc (inc x)

let () = print_int (twice 3)
