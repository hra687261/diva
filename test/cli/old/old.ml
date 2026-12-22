(* `old t` in an `ensures`: the value of `t` before the call. *)
let count = ref 0

let bump x =
  count := !count + x;
  !count
(*@ requires 0 <= x
    ensures count = old count + x && result = count *)

(* `bump` says how much `count` grows, so two calls add `2 * x`. *)
let bump2 x =
  let _ = bump x in
  bump x
(*@ requires 0 <= x
    ensures count = old count + 2 * x *)

;; bump2 3
