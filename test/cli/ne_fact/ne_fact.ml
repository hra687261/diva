(* `x <= y` and `x <> y` give `x - y <= -1`: the fact `x <> y` excludes one value. *)
let g x y = if x <= y then (if x <> y then assert (x + 1 <= y) else ()) else ()

let rec loop i = if i <= 10 then (g i (10 - i); loop (i + 1)) else ()

;; loop 0
