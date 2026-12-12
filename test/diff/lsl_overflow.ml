(* overflow *)
(* [1 lsl 62] wraps around to [min_int] in OCaml. DIVA counts it as an overflow. *)

let result = 1 lsl 62
