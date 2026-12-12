(* Labelled and optional arguments, and [let ... and ...]. *)

let area ~width ~height = width * height

(* [?(step = 1)]: an optional argument with a default *)
let rec count ?(step = 1) ~from n = if from >= n then 0 else 1 + count ~step ~from:(from + step) n

(* [?scale]: an optional argument without a default, an option *)
let scaled ?scale x = match scale with Some s -> s * x | None -> x

let a = 2 and b = 3

let swap x y =
  (* [y] in [x = y] is the parameter: [let x = y and y = x] swaps them *)
  let x = y and y = x in
  x - y

let result =
  let r = area ~height:b ~width:a + count ~from:0 10 + count ~step:3 ~from:0 10 in
  (* [area ~height:4]: a function of [~width] *)
  let tall = area ~height:4 in
  r + scaled 5 + scaled ~scale:2 5 + swap 1 10 + tall ~width:3
