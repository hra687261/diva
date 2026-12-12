(* [List.init] with a negative length raises [Invalid_argument]. *)

let result = List.length (List.init (-1) (fun i -> i))
