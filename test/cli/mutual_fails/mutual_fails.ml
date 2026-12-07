(* Only `half` divides, by `d`, which may be 0. The functions of a group share one flag
   "may fail": `twice` may fail too, since it calls `half`. *)
let rec twice n d = if n <= 0 then 0 else half (n - 1) d
and half n d = if n <= 0 then 0 else 100 / d + twice (n - 1) d
;; twice 3 0
