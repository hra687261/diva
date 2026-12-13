(* Contracts that read the fields of records (`p.x`, `s.top.y`). *)

type point = { x : int; y : int }
type segment = { bottom : point; top : point }

let swap p = { x = p.y; y = p.x }
(*@ r = swap p
    requires 0 <= p.x && p.x <= 100 && 0 <= p.y && p.y <= 100
    ensures r.x = p.y && r.y = p.x *)

let height s = s.top.y - s.bottom.y
(*@ r = height s
    requires 0 <= s.bottom.y && s.bottom.y <= s.top.y && s.top.y <= 100
    ensures r = s.top.y - s.bottom.y *)

let () =
  let q = swap { x = 1; y = 2 } in
  print_int ((q.x * 10) + q.y + height { bottom = q; top = { x = 0; y = 5 } })
