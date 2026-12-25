(* A condition gives facts through `not` and through `let`s *)
let get_let a i = if (let n = Array.length a in i < n) && 0 <= i then a.(i) else 0

let get_not a i = if not (i >= Array.length a) && 0 <= i then a.(i) else 0

(* `i` may be the length: reported *)
let bad_let a i = if (let n = Array.length a in i <= n) && 0 <= i then a.(i) else 0

let bad_not a i = if not (i > Array.length a) && 0 <= i then a.(i) else 0
;;
get_let [| 1; 2 |] 1 + get_not [| 1; 2 |] 0
