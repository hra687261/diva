(* `even` and `odd` are mutually recursive: a group `let rec ... and ...`. `run` evaluates it.
   The analysis doesn't support such groups yet, so `check` says so. *)
let rec even n = if n = 0 then true else odd (n - 1)
and odd n = if n = 0 then false else even (n - 1)
in even 10
