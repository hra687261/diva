(* Eight `if`s in a row. `diva prove` proves the contract with `vc`: each `if` gives a
   numbered integer, so the proof obligation grows with the program, not with the number
   of paths. *)
let f x =
  let a0 = if x < 0 then 0 - x else x in
  let a1 = if a0 < 10 then a0 + 1 else a0 in
  let a2 = if a1 < 20 then a1 + 1 else a1 in
  let a3 = if a2 < 30 then a2 + 1 else a2 in
  let a4 = if a3 < 40 then a3 + 1 else a3 in
  let a5 = if a4 < 50 then a4 + 1 else a4 in
  let a6 = if a5 < 60 then a5 + 1 else a5 in
  let a7 = if a6 < 70 then a6 + 1 else a6 in
  a7
(*@ r = f x
    ensures r >= 0 *)

;; f 5
