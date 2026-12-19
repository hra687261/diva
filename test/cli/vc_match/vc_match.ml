(* `match` on lists built inside functions on integers. `prove` proves the contracts
   with `vc`: the head and the tail of the list are numbered values. *)

let tail_length x = match [x; 2] with [] -> 0 | _ :: t -> List.length t
(*@ r = tail_length x ensures r = 1 *)

let count2 x =
  let l = [x; x] in
  match l with [] -> 0 | _ :: t -> (match t with [] -> 1 | _ :: _ -> 2)
(*@ r = count2 x ensures r = 2 *)

let empty x = match [] with [] -> x | _ :: _ -> 0
(*@ r = empty x ensures r = x *)

;; tail_length 1 + count2 2 + empty 3
