(* `f 0` is 12. `diva analyze` runs `f 0`, finds 12, and so finds no error, but that part of
   the analysis isn't proved. The checker, which is proved, uses the summary of `f`,
   whose result is in [10, +∞], so it can't prove the division. `llm.sh` proposes the
   result of `f`, and the checker proves it. *)
let rec f n = if n < 10 then f (n + 3) else n ;;
let k = 5 * 3 ;;
10 / (f 0 - k)
