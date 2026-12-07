(* The contract of `pong` is wrong: `pong 1` is `2`. `ping_body` is proved, with the
   contract of `pong` assumed at the call. Lean rejects `pong_body`. *)
let rec ping n = if n <= 0 then 0 else 1 + pong (n - 1)
(*@ r = ping n
    requires n >= 0
    ensures r >= 0
    ensures r <= 2 * n *)
and pong n = if n <= 0 then 0 else 2 + ping (n - 1)
(*@ r = pong n
    requires n >= 0
    ensures r >= 0
    ensures r <= n *)
