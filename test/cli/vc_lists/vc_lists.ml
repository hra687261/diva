(* Lists built and measured inside functions on integers. `prove` proves the contracts
   with `vc`: `[]`, `::` and `List.length` give terms of the proof obligation. *)

let three x = List.length [x; x + 1; 0]
(*@ r = three x ensures r = 3 *)

let more x = let l = [x; x] in List.length (0 :: l) + x
(*@ r = more x requires 0 <= x ensures r = x + 3 *)

;; three 5 + more 2
