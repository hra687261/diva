(* Structural equality: [=] and [<>] on lists, tuples, options, variants and records. A
   recursive type, such as [tree], is compared by a recursive function. *)

type tree = Leaf | Node of tree * int * tree
type point = { x : int; y : int }
type cell = { mutable v : int }

let leaf k = Node (Leaf, k, Leaf)
let count b = if b then 1 else 0

let result =
  let t1 = Node (leaf 1, 2, leaf 3) in
  let t2 = Node (leaf 1, 2, leaf 3) in
  let t3 = Node (Leaf, 1, Node (Leaf, 2, leaf 3)) in
  count ([ 1; 2; 3 ] = [ 1; 2; 3 ])
  + count ([ 1; 2 ] <> [ 1; 2; 3 ])
  + count ((1, true) = (1, true))
  + count (Some [ 4 ] = Some [ 4 ])
  + count (None <> Some 1)
  + count (t1 = t2)
  + count (t1 <> t3)
  + count ({ x = 1; y = 2 } = { x = 1; y = 2 })
  + count ({ v = 5 } = { v = 5 })
  + count ([ (1, Leaf) ] = [ (1, leaf 0) ])
