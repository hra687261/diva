(* Adding or subtracting a constant keeps the values that `x` can't be *)
let shift x = if -100 < x && x < 100 && x <> 0 then 100 / (x - 1 + 1) else 0

let flip x = if -100 < x && x < 100 && x <> 0 then 100 / (0 - x) else 0

(* `x + 1` may be 0: reported *)
let bad_shift x = if -100 < x && x < 100 && x <> 0 then 100 / (x + 1) else 0
;;
shift 5 + flip 5
