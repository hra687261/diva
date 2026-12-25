(* `--entry` with arrays: an argument is any array of its type, of any length. *)

let first a = if Array.length a > 0 then a.(0) else 0

let get a i = if 0 <= i && i < Array.length a then a.(i) else 0

(* [a] and [b] may be the same array: the division may be by zero *)
let alias a b =
  if Array.length a > 0 && Array.length b > 0 then begin
    a.(0) <- 1;
    b.(0) <- 0;
    10 / a.(0)
  end
  else 0

(* the same without the write through [b]: the division is still reported, since the
   elements of an argument array aren't followed after a write *)
let no_alias a b =
  if Array.length a > 0 && Array.length b > 0 then begin
    a.(0) <- 1;
    10 / a.(0)
  end
  else 0

(* the cells of an array may differ: the [assert] may fail *)
let same (a : int array) i j =
  if 0 <= i && i < Array.length a && 0 <= j && j < Array.length a then assert (a.(i) = a.(j))

(* [r] and [s] may be the same ref: the division may be by zero *)
let alias_ref r s =
  r := 1;
  s := 0;
  10 / !r

let () =
  print_int
    (first [| 1 |] + get [| 2 |] 0 + alias [| 1 |] [| 1 |] + no_alias [| 1 |] [| 1 |]
    + alias_ref (ref 1) (ref 1));
  same [| 1 |] 0 0
