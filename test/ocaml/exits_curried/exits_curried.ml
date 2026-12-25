(* The same with a function of two parameters. *)
let a = Array.make 1 0

let put x y = a.(0) <- x + y

let () =
  put 0 1;
  put 1 1;
  assert (a.(0) = 1)
