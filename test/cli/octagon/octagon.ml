(* Sums of two terms (octagons). `j = 10 - i` and `i <= 10` give `j >= 0`. `x + y <= 10` and
   `y >= 5` give `x <= 5`. *)
let f i = let j = 10 - i in if i <= 10 then 100 / (j + 1) else 0

let g x y = if x + y <= 10 && y >= 5 then 100 / (6 - x) else 0

let rec loop i = if i <= 20 then (let _ = f i in let _ = g i (20 - i) in loop (i + 1)) else ()

;; loop 0
