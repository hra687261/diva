(* A contract that reads a field that the record doesn't have. *)

type point = { x : int; y : int }

let get p = p.x
(*@ r = get p ensures r = p.z *)

let () = print_int (get { x = 1; y = 2 })
