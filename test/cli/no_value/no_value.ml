(* A field of what is no record, or a call of what is no function, has no value. It
   alarms there, and the code after it is not proved. *)
let field x = x.0 + 1
let call f = f 1 + 1
;; field 2 + call 3
