(* `prove` on a group `let rec ... and ...`: each function is proved with its own contract,
   and the calls of the other function assume its contract. *)
let rec ping n = if n <= 0 then 0 else 1 + pong (n - 1)
(*@ r = ping n
    requires n >= 0
    ensures r >= 0
    ensures r <= 2 * n *)
and pong n = if n <= 0 then 0 else 2 + ping (n - 1)
(*@ r = pong n
    requires n >= 0
    ensures r >= 0
    ensures r <= 2 * n *)

;; assert (ping 4 <= 8)
