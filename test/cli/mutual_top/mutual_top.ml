(* A top-level group of mutually recursive functions, with a contract on each function. *)
let rec even n = if n = 0 then true else odd (n - 1)
(*@ requires n >= 0 *)
and odd n = if n = 0 then false else even (n - 1)
(*@ requires n >= 0 *)

let _ = assert (even 10)
let _ = assert (odd 7)
