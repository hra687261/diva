(* `prove` with exceptions. Proved code never raises: a `raise` must be unreachable,
   and the body of a `try` must not raise. *)
exception Negative

let next x = if x < 0 then raise Negative else x + 1
(*@ requires 0 <= x && x < 100
    ensures result = x + 1 *)

let guarded x = try x + 1 with Negative -> 0
(*@ requires 0 <= x && x < 100
    ensures result = x + 1 *)

(* `x` can be negative, so Lean can't prove `wrong` *)
let wrong x = if x < 0 then failwith "negative" else x
(*@ requires x < 100
    ensures result = x *)
