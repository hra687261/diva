(* More functions of the standard library, from DIVA's prelude: [Int], [Fun], and more of
   [List] and [Option]. *)

let l = List.init 5 (fun i -> i * i)
let total = List.fold_left ( + ) 0 l
let weighted = List.fold_left ( + ) 0 (List.mapi (fun i x -> i * x) l)
let evens, odds = List.partition (fun x -> x mod 2 = 0) l
let halves = List.filter_map (fun x -> if x mod 2 = 0 then Some (x / 2) else None) l
let flat = List.concat [ [ 1; 2 ]; []; [ 3 ] ]
let count = ref 0
let () = List.iteri (fun i x -> count := !count + (i * x)) [ 4; 5; 6 ]

let found =
  match List.find_opt (fun x -> x > 5) l with Some x -> x | None -> 0

let nth = match List.nth_opt l 2 with Some x -> x | None -> -1
let pairs = [ (1, 10); (2, 20) ]
let assoc = match List.assoc_opt 2 pairs with Some v -> v | None -> 0
let member = if List.mem_assoc 3 pairs then 1 else 0
let rev = List.rev_map Int.neg [ 1; 2; 3 ]
let ints = Int.abs (-4) + Int.min 3 9 + Int.max 3 9 + Int.compare 2 5 + Int.succ 0
let opt =
  match Option.bind (Option.some 3) (fun x -> if x > 0 then Some (x * 2) else None) with
  | Some v -> v
  | None -> 0

let joined = match Option.join (Some (Some 7)) with Some v -> v | None -> 0
let listed = List.length (Option.to_list (Some 1) @ Option.to_list None)
let funs = Fun.id 5 + Fun.const 6 () + Fun.flip ( - ) 1 10 + if Fun.negate (fun x -> x > 0) 3 then 1 else 0


let result =
  total + weighted + List.length evens + List.length odds + List.fold_left ( + ) 0 halves
+ List.length flat + !count + found + nth + assoc + member + List.fold_left ( + ) 0 rev + ints + opt
+ joined + listed + funs
