(* Calls of functions with a contract. `diva prove` proves each function with `vc`: a call
   checks the `requires` of the function it calls, then names the result with a numbered
   integer, with the `ensures`. `add` takes two arguments, and `sum` calls itself. *)
let double x = x + x
(*@ r = double x
    requires x >= 0
    ensures r = x + x *)

let quad x = double (double x)
(*@ r = quad x
    requires x >= 0
    ensures r = 4 * x *)

let add x y = x + y
(*@ r = add x y
    ensures r = x + y *)

let add3 x = add (add x 1) 2
(*@ r = add3 x
    ensures r = x + 3 *)

let rec sum n = if n <= 0 then 0 else n + sum (n - 1)
(*@ r = sum n
    requires n >= 0
    ensures r >= n *)

;; quad (add3 (sum 4))
