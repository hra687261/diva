(* `maybe` writes only in one branch: after it, the element is the old one or the new one. *)
let a = Array.make 1 0

let maybe x = if x > 5 then a.(0) <- 7

let () =
  maybe 1;
  maybe 9;
  assert (a.(0) = 0)
