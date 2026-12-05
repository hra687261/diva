(* The constructors of the type `Shape.t`, of the file `shape.ml`, used in another file. *)

let side s = match s with Shape.Square a -> a | Shape.Circle r -> r

let () = print_int (side (Shape.Square 4) + Shape.area (Shape.Circle 2))
