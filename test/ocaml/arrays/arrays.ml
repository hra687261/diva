(* Array literals: `[|a; b; c|]` is an array of 3 copies of `a`, where `b` and `c` are
   then written. The analysis knows its length, and the values of its elements, also after
   a call that writes some of them. *)

let a = [| 4; 2; 8 |]

(* the indices are in bounds, and no element is 0 *)
let b = 100 / a.(0) + 100 / a.(2)

let sum t =
  let s = ref 0 in
  for i = 0 to Array.length t - 1 do
    s := !s + t.(i)
  done;
  !s

let fill t =
  t.(0) <- 5;
  t.(1) <- 0

(* after `fill t`, `t.(0)` is 5 and `t.(2)` is still 1: no division by zero *)
let d =
  let t = Array.make 3 1 in
  fill t;
  100 / t.(0) + 100 / t.(2)

let empty = [||]
let c = Array.length empty
;;

b + sum a + c + d
