(* `j` follows `i`: `i - j` is 0 at each call of `go`, so `i < n` gives `j < n` *)
let copy a =
  let n = Array.length a in
  let b = Array.make n 0 in
  let rec go i j =
    if i < n then (b.(j) <- a.(i); go (i + 1) (j + 1)) else ()
  in
  go 0 0;
  b

(* `go` is also called with `j = i + 1`: `i - j` is in [-1, 0], so `b.(j)` may be out of
   bounds (reported). `commands` analyzes it for any `n`. *)
let shift n =
  if n < 1 || n > 100 then 0
  else
    let b = Array.make n 0 in
    let rec go i j =
      if i < n then (b.(j) <- i; go (i + 1) (j + 1)) else ()
    in
    go 0 0;
    go 0 1;
    b.(0)

(* the fields of a pair are terms of the facts: `fst p < snd p <= Array.length a` *)
let get a (p : int * int) =
  if 0 <= fst p && fst p < snd p && snd p <= Array.length a then a.(fst p) else 0

(* `fst p` may be `Array.length a` (reported) *)
let bad_get a (p : int * int) =
  if 0 <= fst p && fst p <= snd p && snd p <= Array.length a then a.(fst p) else 0
;;
(copy [| 1; 2; 3 |]).(2)
