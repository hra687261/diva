(* After `assert (y <= 10)`, the fact `y = x + 3` gives `x <= 7`, so `8 - x` isn't 0. *)
let rec count n = if n <= 0 then 0 else 1 + count (n - 1)

let f n =
  let x = count n in
  let y = x + 3 in
  assert (y <= 10);
  100 / (8 - x)

;; f 4
