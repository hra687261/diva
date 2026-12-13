(* A record has only its fields: reading the field 2 of a record of 2 fields is a type
   error. *)
let p = {1; 2}
;; p.2
