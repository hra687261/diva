(* A condition on the length of an array gives the bounds of a constant index. *)

let first a = if Array.length a > 0 then a.(0) else 0

let last3 a = if Array.length a = 3 then a.(2) else 0

let via_n a =
  let n = Array.length a in
  if n > 0 then a.(0) else 0

(* these may be out of bounds for some arrays *)
let bad_ge a = if Array.length a >= 0 then a.(0) else 0

let bad_one a = if Array.length a > 0 then a.(1) else 0

let bad_else a = if Array.length a > 0 then 0 else a.(0)

let () =
  let e = [||] and t = [| 1; 2; 3 |] in
  print_int
    (first e + first t + last3 e + last3 t + via_n e + via_n t + bad_ge t + bad_one t
    + bad_else t)
