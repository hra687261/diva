(* Mutually recursive functions: a top-level group, with a contract on each function,
   and a group in an expression. *)
let rec even n = if n = 0 then true else odd (n - 1)
(*@ requires n >= 0 *)

and odd n = if n = 0 then false else even (n - 1)
(*@ requires n >= 0 *)

let () =
  let rec ping n = if n <= 0 then 0 else 1 + pong (n - 1)
  and pong n = if n <= 0 then 0 else 2 + ping (n - 1) in
  assert (even 10 && odd 7 && ping 4 = 6)
