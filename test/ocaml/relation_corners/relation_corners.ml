(* Corner cases of relations between integers, after Miné's zones and octagons. With
   `--entry` (in `commands`), `analyze` checks each function for all its arguments. The
   asserts that zones can't prove are reported: a sum (`x + y`), a disequality, a fact of
   one branch after the `if`, and a name bound again. *)

(* closure over a chain: a < b < c < d < e gives a <= e - 4 *)
let chain a b c d e =
  if (-1000 <= a && a <= 1000) && (-1000 <= e && e <= 1000) && a < b && b < c && c < d && d < e then assert (a <= e - 4)

(* a negative cycle: x < y and y < x can't both hold, the branch is dead *)
let cycle x y =
  if (-1000 <= x && x <= 1000) && (-1000 <= y && y <= 1000) && x < y then if y < x then assert false

(* strict integer bounds: x < y and y < x + 2 give y = x + 1 *)
let tight x y =
  if (-1000 <= x && x <= 1000) && x < y && y < x + 2 then assert (y = x + 1)

(* x + y <= 10 isn't a difference: zones can't use it (it should be reported) *)
let sum x y =
  if (-1000 <= x && x <= 1000) && (-1000 <= y && y <= 1000) && x + y <= 10 && y >= 5 then assert (x <= 5)

(* an equality: x = y and y <= 3 give x <= 3, through the relation *)
let equal x y =
  if (-1000 <= x && x <= 1000) && x = y && y <= 3 then assert (x <= 3)

(* a fact of a branch doesn't survive after the `if` (it should be reported) *)
let join x y =
  if (-1000 <= x && x <= 1000) && (-1000 <= y && y <= 1000) then begin
    let z = if x < y then x else y + 10 in
    assert (z < y)
  end

(* a name (-1000 <= a && a <= 1000)gain: the facts of the first `k` are gone (it should be reported) *)
let shadow x =
  if (-1000 <= x && x <= 1000) then begin
    let k = x + 1 in
    let k = k * 2 in
    assert (k = x + 1)
  end

(* equal bounds: x <= y and y <= x give x = y *)
let antisym x y =
  if (-1000 <= x && x <= 1000) && x <= y && y <= x then assert (x = y)

(* intervals and relations together: x and y in [0, 3] and x + 5 <= y contradict *)
let mixed x y =
  if 0 <= x && x <= 3 && 0 <= y && y <= 3 && x + 5 <= y then assert false

(* back through a `let`: m >= 0 gives n >= -2 *)
let back n =
  if -1000 <= n && n <= 1000 then begin
    let m = n + 2 in
    if m >= 0 then assert (n >= -2)
  end

(* a disequality isn't a difference: x <> y and x <= y don't give x < y (reported) *)
let diseq x y =
  if -1000 <= x && x <= 1000 && x <> y && x <= y then assert (x < y)

(* lengths: i < Array.length t - 1 gives i + 1 < Array.length t *)
let next t i =
  if 0 <= i && i < Array.length t - 1 then t.(i + 1) else 0

(* a strict bound on the other side: y > x gives x <= y - 1 *)
let flip x y =
  if -1000 <= x && x <= 1000 && -1000 <= y && y <= 1000 && y > x then assert (x <= y - 1)

(* a fact from one branch only doesn't hold after the `if` (reported) *)
let branch x y =
  (if x > 0 then (assert (x < y); ()) else ());
  assert (x < y)
;;
chain 1 2 3 4 5; cycle 1 2; tight 1 2; sum 2 5; equal 3 3; join 1 2; shadow (-1);
antisym 4 4; mixed 0 0; back 0; diseq 1 2; flip 1 2;
branch 1 2;
next [| 1; 2 |] 0
