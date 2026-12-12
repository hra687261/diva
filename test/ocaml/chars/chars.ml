(* [char]s: a [char] is its code. [Char.chr] raises [Invalid_argument] for a code
   that isn't from 0 to 255. *)

let next c = Char.chr (Char.code c + 1)

let r = Char.code (next 'a') - Char.code 'a' + Char.code (Char.chr 3)
;;

r
