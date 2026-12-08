(* A top-level group of mutually recursive functions, with a contract on each function.
   `analyze` proves that the program doesn't fail, and `cert` gives a certificate. *)
let rec ping n = if n <= 0 then 0 else 1 + pong (n - 1)
(*@ requires n >= 0 *)
and pong n = if n <= 0 then 0 else 2 + ping (n - 1)
(*@ requires n >= 0 *)

let _ = assert (ping 4 >= 0)
