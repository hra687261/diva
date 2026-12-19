(* `prove` with a constructor. *)
let succ_opt x =
  let o = Some x in
  match o with
  | Some y -> y + 1
  | None -> 0
(*@ requires 0 <= x && x < 100
    ensures result = x + 1 *)
