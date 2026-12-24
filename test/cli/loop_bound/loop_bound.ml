(* The `assert` holds because `i < n` in the loop: no interval of `i` and `n` gives it, but
   the facts between them do, so `cert` writes a certificate. *)
let rec loop i n =
  if i < n then (assert (i + 1 <= n); loop (i + 1) n) else ()

;; loop 0 5
;; loop 0 10
