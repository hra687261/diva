(* A divisor that the facts prove is not 0. In `gap`, `x < y` gives `y - x <> 0`, though the
   loop at the end makes `x` range over [0, 3] and `y` over [1, 4]. *)
let gap x y = if -100 < x && x < y && y < 100 then 10 / (y - x) else 0

(* the fields of a pair are terms of the facts *)
let ratio (p : int * int) =
  if -100 < fst p && fst p < snd p && snd p < 100 then 10 / (snd p - fst p) else 0

let rest (p : int * int) =
  if -100 < fst p && fst p < snd p && snd p < 100 then 10 mod (snd p - fst p) else 0

(* `snd p - fst p` may be 0: reported *)
let bad_ratio (p : int * int) =
  if -100 < fst p && fst p <= snd p && snd p < 100 then 10 / (snd p - fst p) else 0

let bad_rest (p : int * int) =
  if -100 < fst p && fst p <= snd p && snd p < 100 then 10 mod (snd p - fst p) else 0
;;
for i = 0 to 3 do
  ignore (gap i (4 - i))
done
