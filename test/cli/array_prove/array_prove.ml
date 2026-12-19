(* `prove` with a local array. *)
let second x =
  let a = Array.make 3 x in
  a.(1) <- x + 1;
  a.(1) + Array.length a
(*@ requires 0 <= x && x < 100
    ensures result = x + 4 *)
