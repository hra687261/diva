(* [lnot], and [lsl], [asr] and [lsr] by a literal. [asr] rounds down, and [lsr] reads a
   negative number as an unsigned integer. *)

let result =
  lnot 5 + (-9 asr 2) + (9 asr 1) + (3 lsl 4) + (-1 lsr 60) + (100 lsr 2) + (min_int asr 62)
