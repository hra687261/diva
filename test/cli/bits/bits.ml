(* Bit operations. With `x` in [0, 1000] and `k` in [0, 3], the assertions of `f` hold:
   the analysis proves the intervals of the results. *)
let f x k =
  let a = x land 255 in
  let b = x asr k in
  let c = x lsl k in
  let d = x lor 7 in
  let e = x lxor k in
  let g = (x - 2000) land (k - 8) in
  assert (0 <= a && a <= 255);
  assert (0 <= b && b <= 1000);
  assert (0 <= c && c <= 8000);
  assert (7 <= d && d <= 1023);
  assert (0 <= e && e <= 1023);
  assert (-2048 <= g && g <= 2047);
  a + b + c + d + e + g

;; f (5000 land 1000) (3 land 7) + (-9 asr 1)
