import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the name of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun
  | "%loop" => some <| fun ρ => {
      pre := fun
        | [arg₀] => ∃ (i : Int) (n : Int), arg₀ = .int i ∧ ρ.lookup "n" = some (.int n) ∧ ((-2147483648) ≤ n) ∧ (n ≤ 2147483647) ∧ ((0 ≤ n) ∧ (n ≤ 1000)) ∧ ((-2147483648) ≤ i) ∧ (i ≤ 2147483647) ∧ ((0 ≤ i) ∧ (i ≤ n))
        | _ => False
      post := fun _ res₀ => ∃ (n : Int) (result : Int), ρ.lookup "n" = some (.int n) ∧ res₀ = .int result ∧ ((-2147483648) ≤ result) ∧ (result ≤ 2147483647) ∧ (result = n) }
  | "%loop%2" => some <| fun ρ => {
      pre := fun
        | [arg₀, arg₁] => ∃ (i : Int) (s : Int) (n : Int), arg₀ = .int i ∧ arg₁ = .int s ∧ ρ.lookup "n" = some (.int n) ∧ ((-2147483648) ≤ n) ∧ (n ≤ 2147483647) ∧ ((0 ≤ n) ∧ (n ≤ 1000)) ∧ ((-2147483648) ≤ i) ∧ (i ≤ 2147483647) ∧ ((-2147483648) ≤ s) ∧ (s ≤ 2147483647) ∧ ((0 ≤ i) ∧ (i ≤ n)) ∧ (s = (2 * i))
        | _ => False
      post := fun _ res₀ => ∃ (n : Int) (result : Int), ρ.lookup "n" = some (.int n) ∧ res₀ = .int result ∧ ((-2147483648) ≤ result) ∧ (result ≤ 2147483647) ∧ (result = (2 * n)) }
  | "%loop%4" => some <| fun _ => {
      pre := fun
        | [arg₀] => ∃ (n : Int), arg₀ = .int n ∧ ((-2147483648) ≤ n) ∧ (n ≤ 2147483647) ∧ ((0 ≤ n) ∧ (n ≤ 1000))
        | _ => False
      post := fun _ res₀ => ∃ (result : Int), res₀ = .int result ∧ ((-2147483648) ≤ result) ∧ (result ≤ 2147483647) ∧ (result = 0) }
  | "%loop%8" => some <| fun ρ => {
      pre := fun
        | [arg₀, arg₁] => ∃ (i : Int) (s : Int) (n : Int), arg₀ = .int i ∧ arg₁ = .int s ∧ ρ.lookup "n" = some (.int n) ∧ ((-2147483648) ≤ n) ∧ (n ≤ 2147483647) ∧ ((0 ≤ n) ∧ (n ≤ 100)) ∧ ((-2147483648) ≤ i) ∧ (i ≤ 2147483647) ∧ ((-2147483648) ≤ s) ∧ (s ≤ 2147483647) ∧ ((0 ≤ i) ∧ ((i ≤ n) ∧ (s = (10 * i))))
        | _ => False
      post := fun _ res₀ => ∃ (n : Int) (result : Int), ρ.lookup "n" = some (.int n) ∧ res₀ = .int result ∧ ((-2147483648) ≤ result) ∧ (result ≤ 2147483647) ∧ (result = (10 * n)) }
  | "%loop%9" => some <| fun ρ => {
      pre := fun
        | [arg₀, arg₁] => ∃ (j : Int) (s : Int) (n : Int) (i : Int), arg₀ = .int j ∧ arg₁ = .int s ∧ ρ.lookup "n" = some (.int n) ∧ ρ.lookup "i" = some (.int i) ∧ ((-2147483648) ≤ n) ∧ (n ≤ 2147483647) ∧ ((0 ≤ n) ∧ (n ≤ 100)) ∧ ((-2147483648) ≤ j) ∧ (j ≤ 2147483647) ∧ ((-2147483648) ≤ s) ∧ (s ≤ 2147483647) ∧ ((0 ≤ j) ∧ ((j ≤ 10) ∧ ((0 ≤ i) ∧ ((i < n) ∧ (s = ((10 * i) + j))))))
        | _ => False
      post := fun _ res₀ => ∃ (n : Int) (result : Int), ρ.lookup "n" = some (.int n) ∧ res₀ = .int result ∧ ((-2147483648) ≤ result) ∧ (result ≤ 2147483647) ∧ (result = (10 * n)) }
  | "%loop%17" => some <| fun ρ => {
      pre := fun
        | [arg₀] => ∃ (i : Int) (n : Int), arg₀ = .int i ∧ ρ.lookup "n" = some (.int n) ∧ ((-2147483648) ≤ n) ∧ (n ≤ 2147483647) ∧ ((-2147483648) ≤ i) ∧ (i ≤ 2147483647) ∧ ((0 ≤ i) ∧ (i ≤ 100))
        | _ => False
      post := fun _ res₀ => ∃ (result : Int), res₀ = .int result ∧ ((-2147483648) ≤ result) ∧ (result ≤ 2147483647) }
  | "%loop%34" => some <| fun _ => {
      pre := fun
        | [arg₀, arg₁] => ∃ (k : Int) (s : Int), arg₀ = .int k ∧ arg₁ = .int s ∧ ((-2147483648) ≤ k) ∧ (k ≤ 2147483647) ∧ ((-2147483648) ≤ s) ∧ (s ≤ 2147483647) ∧ ((0 ≤ k) ∧ ((k ≤ 5) ∧ (s = (3 * k))))
        | _ => False
      post := fun _ res₀ => ∃ (result : Int), res₀ = .int result ∧ ((-2147483648) ≤ result) ∧ (result ≤ 2147483647) }
  | _ => none

/-- `let count n = ...`, with its contract. -/
def count_fn : RecFun where
  name := "count"
  f := none
  x := "n"
  body := (.letin "i" (.int 0) (.letrec "%loop" "i" (.ite (.binop .lt (.var "i") (.var "n")) (.letin "i" (.letin "%r" (.binop .add (.var "i") (.int 1)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.app (.var "%loop") (.var "i"))) (.letin "%call" .unit (.letin "i" (.var "i") (.var "i")))) (.app (.var "%loop") (.var "i"))))
  ρ := []
  spec := {
    pre := fun
      | [arg₀] => ∃ (n : Int), arg₀ = .int n ∧ ((-2147483648) ≤ n) ∧ (n ≤ 2147483647) ∧ ((0 ≤ n) ∧ (n ≤ 1000))
      | _ => False
    post := fun
      | [arg₀], res₀ => ∃ (n : Int) (result : Int), arg₀ = .int n ∧ res₀ = .int result ∧
        ((-2147483648) ≤ result) ∧ (result ≤ 2147483647) ∧ (result = n)
      | _, _ => False }

/-- The proof obligation of `count`. If the proof fails, write one by hand. -/
theorem count_body : count_fn.BodyOk loopContracts [] := by
  intro va μ ⟨n, hva, hpre⟩
  subst hva
  simp [count_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_subst_omega

/-- `count` meets its contract: every call of `count` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem count_correct : count_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := []) ⟨trivial, count_body⟩

/-- `let twice n = ...`, with its contract. -/
def twice_fn : RecFun where
  name := "twice"
  f := none
  x := "n"
  body := (.letin "s" (.int 0) (.letin "i" (.int 0) (.letrec "%loop%2" "i" (.lam "s" (.ite (.binop .lt (.var "i") (.var "n")) (.letin "s" (.letin "%r" (.binop .add (.var "s") (.int 2)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.letin "i" (.letin "%r" (.binop .add (.var "i") (.int 1)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.app (.app (.var "%loop%2") (.var "i")) (.var "s")))) (.letin "%call" .unit (.letin "i" (.var "i") (.letin "s" (.var "s") (.var "s")))))) (.app (.app (.var "%loop%2") (.var "i")) (.var "s")))))
  ρ := [("count", count_fn.clos)]
  spec := {
    pre := fun
      | [arg₀] => ∃ (n : Int), arg₀ = .int n ∧ ((-2147483648) ≤ n) ∧ (n ≤ 2147483647) ∧ ((0 ≤ n) ∧ (n ≤ 1000))
      | _ => False
    post := fun
      | [arg₀], res₀ => ∃ (n : Int) (result : Int), arg₀ = .int n ∧ res₀ = .int result ∧
        ((-2147483648) ≤ result) ∧ (result ≤ 2147483647) ∧ (result = (2 * n))
      | _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice_body : twice_fn.BodyOk loopContracts [count_fn] := by
  intro va μ ⟨n, hva, hpre⟩
  subst hva
  simp [twice_fn, count_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_subst_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice_correct : twice_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [count_fn]) ⟨⟨trivial, count_body⟩, twice_body⟩

/-- `let down n = ...`, with its contract. -/
def down_fn : RecFun where
  name := "down"
  f := none
  x := "n"
  body := (.letrec "%loop%4" "n" (.ite (.binop .gt (.var "n") (.int 0)) (.letin "n" (.letin "%r" (.binop .sub (.var "n") (.int 1)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.app (.var "%loop%4") (.var "n"))) (.letin "%call" .unit (.letin "n" (.var "n") (.var "n")))) (.app (.var "%loop%4") (.var "n")))
  ρ := [("twice", twice_fn.clos), ("count", count_fn.clos)]
  spec := {
    pre := fun
      | [arg₀] => ∃ (n : Int), arg₀ = .int n ∧ ((-2147483648) ≤ n) ∧ (n ≤ 2147483647) ∧ ((0 ≤ n) ∧ (n ≤ 1000))
      | _ => False
    post := fun
      | [arg₀], res₀ => ∃ (n : Int) (result : Int), arg₀ = .int n ∧ res₀ = .int result ∧
        ((-2147483648) ≤ result) ∧ (result ≤ 2147483647) ∧ (result = 0)
      | _, _ => False }

/-- The proof obligation of `down`. If the proof fails, write one by hand. -/
theorem down_body : down_fn.BodyOk loopContracts [twice_fn, count_fn] := by
  intro va μ ⟨n, hva, hpre⟩
  subst hva
  simp [down_fn, twice_fn, count_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_subst_omega

/-- `down` meets its contract: every call of `down` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem down_correct : down_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice_fn, count_fn]) ⟨⟨⟨trivial, count_body⟩, twice_body⟩, down_body⟩

/-- `let tens n = ...`, with its contract. -/
def tens_fn : RecFun where
  name := "tens"
  f := none
  x := "n"
  body := (.letin "s" (.int 0) (.letin "i" (.int 0) (.letrec "%loop%8" "i" (.lam "s" (.ite (.binop .lt (.var "i") (.var "n")) (.letin "j" (.int 0) (.letrec "%loop%9" "j" (.lam "s" (.ite (.binop .lt (.var "j") (.int 10)) (.letin "s" (.letin "%r" (.binop .add (.var "s") (.int 1)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.letin "j" (.letin "%r" (.binop .add (.var "j") (.int 1)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.app (.app (.var "%loop%9") (.var "j")) (.var "s")))) (.letin "%call" .unit (.letin "j" (.var "j") (.letin "s" (.var "s") (.letin "i" (.letin "%r" (.binop .add (.var "i") (.int 1)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.app (.app (.var "%loop%8") (.var "i")) (.var "s")))))))) (.app (.app (.var "%loop%9") (.var "j")) (.var "s")))) (.letin "%call" .unit (.letin "i" (.var "i") (.letin "s" (.var "s") (.var "s")))))) (.app (.app (.var "%loop%8") (.var "i")) (.var "s")))))
  ρ := [("down", down_fn.clos), ("twice", twice_fn.clos), ("count", count_fn.clos)]
  spec := {
    pre := fun
      | [arg₀] => ∃ (n : Int), arg₀ = .int n ∧ ((-2147483648) ≤ n) ∧ (n ≤ 2147483647) ∧ ((0 ≤ n) ∧ (n ≤ 100))
      | _ => False
    post := fun
      | [arg₀], res₀ => ∃ (n : Int) (result : Int), arg₀ = .int n ∧ res₀ = .int result ∧
        ((-2147483648) ≤ result) ∧ (result ≤ 2147483647) ∧ (result = (10 * n))
      | _, _ => False }

/-- The proof obligation of `tens`. If the proof fails, write one by hand. -/
theorem tens_body : tens_fn.BodyOk loopContracts [down_fn, twice_fn, count_fn] := by
  intro va μ ⟨n, hva, hpre⟩
  subst hva
  simp [tens_fn, down_fn, twice_fn, count_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_subst_omega

/-- `tens` meets its contract: every call of `tens` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tens_correct : tens_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [down_fn, twice_fn, count_fn]) ⟨⟨⟨⟨trivial, count_body⟩, twice_body⟩, down_body⟩, tens_body⟩

/-- `let steps n = ...`, without a contract: it gets the empty contract. Its proof
    says that `steps` doesn't fail on integers. -/
def steps_fn : RecFun where
  name := "steps"
  f := none
  x := "n"
  body := (.letin "i" (.int 0) (.letrec "%loop%17" "i" (.ite (.ite (.binop .lt (.var "i") (.var "n")) (.binop .lt (.var "i") (.int 100)) (.bool false)) (.letin "i" (.letin "%r" (.binop .add (.var "i") (.int 1)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.app (.var "%loop%17") (.var "i"))) (.letin "%call" .unit (.letin "i" (.var "i") (.var "i")))) (.app (.var "%loop%17") (.var "i"))))
  ρ := [("tens", tens_fn.clos), ("down", down_fn.clos), ("twice", twice_fn.clos), ("count", count_fn.clos)]
  spec := {
    pre := fun
      | [arg₀] => ∃ (n : Int), arg₀ = .int n ∧ ((-2147483648) ≤ n) ∧ (n ≤ 2147483647)
      | _ => False
    post := fun
      | [arg₀], res₀ => ∃ (n : Int) (result : Int), arg₀ = .int n ∧ res₀ = .int result ∧
        ((-2147483648) ≤ result) ∧ (result ≤ 2147483647)
      | _, _ => False }

/-- The proof obligation of `steps`. If the proof fails, write one by hand. -/
theorem steps_body : steps_fn.BodyOk loopContracts [tens_fn, down_fn, twice_fn, count_fn] := by
  intro va μ ⟨n, hva, hpre⟩
  subst hva
  simp [steps_fn, tens_fn, down_fn, twice_fn, count_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_subst_omega

/-- `steps` meets its contract: every call of `steps` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem steps_correct : steps_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [tens_fn, down_fn, twice_fn, count_fn]) ⟨⟨⟨⟨⟨trivial, count_body⟩, twice_body⟩, down_body⟩, tens_body⟩, steps_body⟩

/-- The proof obligation of the top-level expression `(let _ = (steps 7) in (let s = 0 in (let k = 0 in (let rec %loop%34 k = (fun s -> (if (k < 5) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (let k = (let %r = (k + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop%34 k) s))) else (let %call = () in (let k = k in (let s = s in (let %r = ((let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (down 5)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))) in ((%loop%34 k) s)))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [steps_fn, tens_fn, down_fn, twice_fn, count_fn] (.letin "_" (.app (.var "steps") (.int 7)) (.letin "s" (.int 0) (.letin "k" (.int 0) (.letrec "%loop%34" "k" (.lam "s" (.ite (.binop .lt (.var "k") (.int 5)) (.letin "s" (.letin "%r" (.binop .add (.var "s") (.int 3)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.letin "k" (.letin "%r" (.binop .add (.var "k") (.int 1)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.app (.app (.var "%loop%34") (.var "k")) (.var "s")))) (.letin "%call" .unit (.letin "k" (.var "k") (.letin "s" (.var "s") (.letin "%r" (.binop .add (.letin "%r" (.binop .add (.letin "%r" (.binop .add (.letin "%r" (.binop .add (.app (.var "count") (.int 3)) (.app (.var "twice") (.int 4))) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.app (.var "down") (.int 5))) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.app (.var "tens") (.int 2))) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.var "s")) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r")))))))) (.app (.app (.var "%loop%34") (.var "k")) (.var "s")))))) (fun _ _ => True) [("steps", steps_fn.clos), ("tens", tens_fn.clos), ("down", down_fn.clos), ("twice", twice_fn.clos), ("count", count_fn.clos)] μ := by
  simp [steps_fn, tens_fn, down_fn, twice_fn, count_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_subst_omega

/-- The top-level expression `(let _ = (steps 7) in (let s = 0 in (let k = 0 in (let rec %loop%34 k = (fun s -> (if (k < 5) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (let k = (let %r = (k + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop%34 k) s))) else (let %call = () in (let k = k in (let s = s in (let %r = ((let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (down 5)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))) in ((%loop%34 k) s)))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin "_" (.app (.var "steps") (.int 7)) (.letin "s" (.int 0) (.letin "k" (.int 0) (.letrec "%loop%34" "k" (.lam "s" (.ite (.binop .lt (.var "k") (.int 5)) (.letin "s" (.letin "%r" (.binop .add (.var "s") (.int 3)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.letin "k" (.letin "%r" (.binop .add (.var "k") (.int 1)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.app (.app (.var "%loop%34") (.var "k")) (.var "s")))) (.letin "%call" .unit (.letin "k" (.var "k") (.letin "s" (.var "s") (.letin "%r" (.binop .add (.letin "%r" (.binop .add (.letin "%r" (.binop .add (.letin "%r" (.binop .add (.app (.var "count") (.int 3)) (.app (.var "twice") (.int 4))) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.app (.var "down") (.int 5))) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.app (.var "tens") (.int 2))) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.var "s")) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r")))))))) (.app (.app (.var "%loop%34") (.var "k")) (.var "s")))))) (fun _ _ => True) [("steps", steps_fn.clos), ("tens", tens_fn.clos), ("down", down_fn.clos), ("twice", twice_fn.clos), ("count", count_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [steps_fn, tens_fn, down_fn, twice_fn, count_fn]) ⟨⟨⟨⟨⟨trivial, count_body⟩, twice_body⟩, down_body⟩, tens_body⟩, steps_body⟩ (top1_wp μ)
