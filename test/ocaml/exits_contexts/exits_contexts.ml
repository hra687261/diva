(* `put` is called in two contexts that write different values. The arrays after a call
   cover both, so the `assert`, which holds only for the first one, may fail. *)
let a = Array.make 1 0

let put x = a.(0) <- x

let () =
  put 1;
  put 2;
  assert (a.(0) = 1)
