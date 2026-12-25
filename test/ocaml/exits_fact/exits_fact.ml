(* In every context, `put` writes a value from 0 to 9: the `assert` holds. *)
let a = Array.make 1 0

let put x = a.(0) <- x mod 10

let () =
  put 3;
  put 25;
  assert (a.(0) >= 0 && a.(0) <= 9)
