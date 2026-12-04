(* `prove` with a local ref. *)
let add x =
  let r = ref 1 in
  r := !r + x;
  !r
(*@ requires 0 <= x && x < 100
    ensures result = x + 1 *)
