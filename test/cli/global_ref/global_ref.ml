(* `prove` with a global ref: a contract names it, for its value. *)
let total = ref 0

let add x =
  total := !total + x;
  !total
(*@ requires 0 <= x && 0 <= total
    ensures result = total && total >= x *)

let double x = 2 * x
(*@ ensures result = 2 * x *)

(* `double` doesn't write `total`, so `total` is still `5` after it. *)
;; let _ = add 5 in
   let _ = double 3 in
   add 1
