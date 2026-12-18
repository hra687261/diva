let a = Array.make 11 0

(* `x - 1` has an overflow check around it, and `x - 1 < 10` still bounds `x` by 10 *)
let shifted x =
  if x >= 0 && x - 1 < 10 then a.(x) else 0

(* `y < 0 || y > 10` leaves out [0, 10], so `z` is never 0 *)
let outside y =
  let z = if y < 0 || y > 10 then y else 20 in
  100 / z

(* `x >= 0 && x < 10` is false: `x` is below 0 or at least 10, never 0 *)
let neither x =
  if x >= 0 && x < 10 then 0 else 100 / x
;;
shifted 3 + outside 12 + neither 20
