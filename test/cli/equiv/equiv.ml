(* `diva equiv` compares `clamp` here with `clamp` in `clamp.rs` and in `unchecked.rs`
   (see `commands`). The two tests are in the other order: the results are equal only
   when `lo <= hi`. *)
let clamp x lo hi = if x < lo then lo else if x > hi then hi else x
(*@ r = clamp x lo hi
    requires lo <= hi
    ensures lo <= r && r <= hi *)

;; clamp 5 0 10
