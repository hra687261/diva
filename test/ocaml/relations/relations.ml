(* Relations between integers: in the loops, `analyze` knows that `i <= Array.length t - 1`,
   from the bound of the loop, so `t.(i)` is in bounds whatever the length of `t`. The
   arrays have the lengths 3 and 7, so the intervals alone only know that `i` is at most 6
   and the length at least 3. *)

let make n = Array.make n 0

let fill t =
  for i = 0 to Array.length t - 1 do
    t.(i) <- i
  done

(* the same, with the length in a name *)
let fill2 t =
  let n = Array.length t in
  for i = 0 to n - 1 do
    t.(i) <- 2 * i
  done

let a = make 3
let b = make 7
;;

fill a;
fill b;
fill2 b;
(* the last element of `b`: `Array.length b - 1` is less than the length of `b` *)
a.(2) + b.(Array.length b - 1)
