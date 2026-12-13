(* `prove` on functions that build records and read their fields. The parameters are
   integers: a record parameter needs a type, which the native language doesn't give. *)
let sum a = let p = {a; 2} in p.0 + p.1
(*@ ensures result = a + 2 *)

let bump a =
  let q = {a; 1} in
  let q = {q with 0 = q.0 + q.1} in
  q.0
(*@ ensures result = a + 1 *)

(* reading the field 2 of a record of 2 fields fails, so Lean can't prove `wrong` *)
let wrong a = let p = {a; a} in p.2
(*@ ensures result = a *)

;; sum 1 + bump 2
