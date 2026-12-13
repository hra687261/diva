(* Records: `{a; b}` is the record of the fields `a` and `b`, `r.i` is the field `i` of
   `r`, from 0, and `{r with i = v}` is a copy of `r` with the field `i` replaced by `v`.
   The analysis and `prove` don't handle records yet. *)
let swap p = {p.1; p.0}

let p = {1; 2}
let q = {p with 0 = 10}
let nested = {{3; 4}; 5}

(* `swap q` is `{2; 10}`, and `p` is still `{1; 2}`: 2 + 100 + 1 + 4 *)
;; (swap q).0 + q.0 * 10 + p.0 + nested.0.1
