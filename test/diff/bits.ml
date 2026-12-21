(* [land], [lor], [lxor] on negative numbers, and [lsl], [asr] and [lsr] by an amount that
   isn't a literal. [lsr] reads a negative number as an unsigned integer. *)

let left k = 3 lsl k
let right k = (-100 asr k) + ((-100 lsr k) land 1023) + (100 lsr k)

let result =
  ((-6) land 13) + ((-6) land (-13)) + (6 lor (-13)) + ((-6) lxor (-13)) + (6 lxor (-13))
  + left 0 + left 5 + right 0 + right 1 + right 5 + right 62
