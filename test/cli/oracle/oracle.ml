(* `f 0` is -5. `diva analyze` runs `f 0`, finds -5, and so finds no error, but that part of
   the analysis isn't proved. The checker, which is proved, uses the summary of `f`,
   whose result is in [-5, +∞], so it can't prove the division. `llm.sh` proposes the
   result of `f`, and the checker proves it. *)
let rec f n = if n >= 100 then n - 105 else f (n + 2) ;;
10 / f 0
