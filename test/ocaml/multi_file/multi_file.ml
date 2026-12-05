(* A program of two files: `lib.ml`, the module `Lib`, comes first. *)

let twice x = Lib.next (Lib.next x)
(*@ r = twice x requires 0 <= x && x < 50 ensures r = x + 2 *)

let () = print_int (twice 4 + !Lib.total)
