(* A shift by a negative amount fails. `2 land 5` is 0, but the analysis knows only that it
   is in [0, 2]: `k` may be -1. *)
let shift x k = x lsl k

;; shift 1 (1 - (2 land 5))
