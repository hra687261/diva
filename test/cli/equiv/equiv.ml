(* `diva equiv` compares `clamp` here with `clamp` in `clamp.rs` and in `unchecked.rs`,
   and `twice` with `twice` in `twice.rs` (see `commands`). In `clamp`, the two tests
   are in the other order: the results are equal only when `lo <= hi`. *)
let clamp x lo hi = if x < lo then lo else if x > hi then hi else x
(*@ r = clamp x lo hi
    requires lo <= hi
    ensures lo <= r && r <= hi *)

(* `twice` overflows from 2^61 here (63-bit `int`), and from 2^62 in `twice.rs` (`i64`). *)
let twice x = x + x

;; clamp 5 0 10
