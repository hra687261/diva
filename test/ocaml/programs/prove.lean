import Diva.Verify.Vc
import Diva.Verify.Tactics

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `length`. -/
def length₀_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ («%t1₁» : Diva.Value), arg0 = «%t1₁» ∧ («%t1₁».isProperList = true ∧ «%t1₁».allInts = true) ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ («%t1₁» : Diva.Value) (result : Int), arg0 = «%t1₁» ∧ («%t1₁».isProperList = true ∧ «%t1₁».allInts = true) ∧ res = .int result ∧ ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903)
      | _, _, _, _ => False }

/-- `let rec length %t1 = ...`, without a contract: it gets the empty contract. Its proof
    says that `length` doesn't fail on integers. -/
def length₀_fn : RecFun where
  name := ⟨0, "length"⟩
  recursive := true
  x := ⟨1, "%t1"⟩
  body := (.matchList (.var ⟨1, "%t1"⟩) (.int 0) ⟨2, "_"⟩ ⟨3, "t"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨0, "length"⟩) (.var ⟨3, "t"⟩))) (.letin ⟨4, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))
  ρ := []
  spec := length₀_spec

/-- The result of `length` is an integer. -/
theorem length₀_gives : length₀_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [length₀_spec] at h
  split at h
  · obtain ⟨_, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `length`. If the proof fails, write one by hand. -/
theorem length₀_body : length₀_fn.BodyOk .none [length₀_fn] := by
  intro va μ ⟨«%t1₁», hva, hl, hpre⟩
  subst va
  apply Vc.vc_body [] [⟨1, "%t1"⟩] [] []
    (fun (result_v : Value) (μ' : Store) => ∃ (result : Int), result_v = .int result ∧ ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903))
    [(⟨0, "length"⟩, some ⟨1, [], .int⟩)] [] [] true
    (.and (.isList (.var ⟨1, "%t1"⟩)) (.forall_ .val .tt (.forall_ .val (.imp (.not (.veq (.var ⟨1, "%t1"⟩) .nil)) (.veq (.var ⟨1, "%t1"⟩) (.cons (.tmp 0) (.tmp 1)))) (.and (.imp (.not (.veq (.var ⟨1, "%t1"⟩) .nil)) (.pre ⟨0, "length"⟩ [(.tmp 1)] .init)) (.forall_ .int .tt (.forall_ .store (.imp (.not (.veq (.var ⟨1, "%t1"⟩) .nil)) (.postOf ⟨0, "length"⟩ [(.tmp 1)] .init (.int (.tmp 2)) (.tmp 3))) (.forall_ .int (.imp (.not (.veq (.var ⟨1, "%t1"⟩) .nil)) (.eq (.tmp 4) (.add (.lit 1) (.tmp 2)))) (.and (.imp (.not (.veq (.var ⟨1, "%t1"⟩) .nil)) (.and (.le (.lit (-4611686018427387904)) (.tmp 4)) (.le (.tmp 4) (.lit 4611686018427387903)))) (.forall_ .int (.and (.imp (.veq (.var ⟨1, "%t1"⟩) .nil) (.eq (.tmp 5) (.lit 0))) (.imp (.not (.veq (.var ⟨1, "%t1"⟩) .nil)) (.eq (.tmp 5) (.tmp 4)))) (.forall_ .store (.and (.imp (.veq (.var ⟨1, "%t1"⟩) .nil) (.seq (.tmp 6) .init)) (.imp (.not (.veq (.var ⟨1, "%t1"⟩) .nil)) (.seq (.tmp 6) (.tmp 3)))) (.post (.tmp 6) [(.int (.tmp 5))])))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl, rfl, length₀_gives⟩, trivial⟩) trivial
    (fun _ _ ⟨result, hres, h⟩ => .intro «%t1₁» (.intro result (⟨rfl, hl, hres, h⟩)))
  kernel_show (((Value.isProperList «%t1₁» = true) ∧ (∀ t0 : Value, True → (∀ t1 : Value, ((¬ («%t1₁» = Value.nil)) → («%t1₁» = (Value.cons t0 t1))) → (((¬ («%t1₁» = Value.nil)) → (length₀_spec.pre [t1] (μ))) ∧ (∀ t2 : Int, True → (∀ t3 : Store, ((¬ («%t1₁» = Value.nil)) → (length₀_spec.post [t1] (μ) (Value.int t2) (t3))) → (∀ t4 : Int, ((¬ («%t1₁» = Value.nil)) → (t4 = ((1 : Int) + t2))) → (((¬ («%t1₁» = Value.nil)) → (((-4611686018427387904 : Int) ≤ t4) ∧ (t4 ≤ (4611686018427387903 : Int)))) ∧ (∀ t5 : Int, (((«%t1₁» = Value.nil) → (t5 = (0 : Int))) ∧ ((¬ («%t1₁» = Value.nil)) → (t5 = t4))) → (∀ t6 : Store, (((«%t1₁» = Value.nil) → (t6 = μ)) ∧ ((¬ («%t1₁» = Value.nil)) → (t6 = t3))) → (∃ (result : Int), (Value.int t5) = .int result ∧ ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903)))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, length₀_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `length` meets its contract: every call of `length` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem length₀_correct : length₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [length₀_fn]) (.cons .nil length₀_body) (by simp)

/-- The contract of `head`. -/
def head₉_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (l₅ : Diva.Value), arg0 = l₅ ∧ l₅.isProperList = true ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (l₅ : Diva.Value) (result : Int), arg0 = l₅ ∧ l₅.isProperList = true ∧ res = .int result ∧ True
      | _, _, _, _ => False }

/-- `let head l = ...`, without a contract: it gets the empty contract. Its proof
    says that `head` doesn't fail on integers. -/
def head₉_fn : RecFun where
  name := ⟨9, "head"⟩
  recursive := false
  x := ⟨5, "l"⟩
  body := (.matchList (.var ⟨5, "l"⟩) (.raise (.ctor ⟨6, "Empty"⟩ .unit)) ⟨7, "x"⟩ ⟨8, "_"⟩ (.var ⟨7, "x"⟩))
  ρ := [(⟨0, "length"⟩, length₀_fn.clos)]
  spec := head₉_spec

/-- The result of `head` is an integer. -/
theorem head₉_gives : head₉_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [head₉_spec] at h
  split at h
  · obtain ⟨_, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `head`. If the proof fails, write one by hand. -/
theorem head₉_body : head₉_fn.BodyOk .none [head₉_fn, length₀_fn] := by
  intro va μ ⟨l₅, hva, hl, hpre⟩
  subst va
  apply Vc.vc_body [] [⟨5, "l"⟩] [] []
    (fun (result_v : Value) (μ' : Store) => ∃ (result : Int), result_v = .int result ∧ True)
    [(⟨9, "head"⟩, none), (⟨0, "length"⟩, none)] [] [] true
    (.and (.isList (.var ⟨5, "l"⟩)) (.and (.not (.veq (.var ⟨5, "l"⟩) .nil)) (.forall_ .val .tt (.forall_ .val (.imp (.not (.veq (.var ⟨5, "l"⟩) .nil)) (.veq (.var ⟨5, "l"⟩) (.cons (.tmp 0) (.tmp 1)))) (.and (.isInt (.tmp 0)) (.forall_ .int (.veq (.tmp 0) (.int (.tmp 2))) (.post .init [(.int (.tmp 2))])))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨result, hres, h⟩ => .intro l₅ (.intro result (⟨rfl, hl, hres, h⟩)))
  kernel_show (((Value.isProperList l₅ = true) ∧ ((¬ (l₅ = Value.nil)) ∧ (∀ t0 : Value, True → (∀ t1 : Value, ((¬ (l₅ = Value.nil)) → (l₅ = (Value.cons t0 t1))) → ((Value.isInt t0 = true) ∧ (∀ t2 : Int, (t0 = (Value.int t2)) → (∃ (result : Int), (Value.int t2) = .int result ∧ True))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `head` meets its contract: every call of `head` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem head₉_correct : head₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [head₉_fn, length₀_fn]) (.cons (.cons .nil length₀_body) head₉_body) (by simp)

/-- The contract of `safe_head`. -/
def safe_head₁₃_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (l₁₀ : Diva.Value), arg0 = l₁₀ ∧ (l₁₀.isProperList = true ∧ l₁₀.allInts = true) ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (l₁₀ : Diva.Value) (result : Int), arg0 = l₁₀ ∧ (l₁₀.isProperList = true ∧ l₁₀.allInts = true) ∧ res = .int result ∧ ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903)
      | _, _, _, _ => False }

/-- `let safe_head l = ...`, without a contract: it gets the empty contract. Its proof
    says that `safe_head` doesn't fail on integers. -/
def safe_head₁₃_fn : RecFun where
  name := ⟨13, "safe_head"⟩
  recursive := false
  x := ⟨10, "l"⟩
  body := (.tryw (.app (.var ⟨9, "head"⟩) (.var ⟨10, "l"⟩)) ⟨11, "%exn"⟩ (.ctorCase (.var ⟨11, "%exn"⟩) ⟨6, "Empty"⟩ ⟨12, "_"⟩ (.int 0) (.raise (.var ⟨11, "%exn"⟩))))
  ρ := [(⟨9, "head"⟩, head₉_fn.clos), (⟨0, "length"⟩, length₀_fn.clos)]
  spec := safe_head₁₃_spec

/-- The result of `safe_head` is an integer. -/
theorem safe_head₁₃_gives : safe_head₁₃_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [safe_head₁₃_spec] at h
  split at h
  · obtain ⟨_, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `safe_head`. If the proof fails, write one by hand. -/
theorem safe_head₁₃_body : safe_head₁₃_fn.BodyOk .none [safe_head₁₃_fn, head₉_fn, length₀_fn] := by
  intro va μ ⟨l₁₀, hva, hl, hpre⟩
  subst va
  apply Vc.vc_body [] [⟨10, "l"⟩] [] []
    (fun (result_v : Value) (μ' : Store) => ∃ (result : Int), result_v = .int result ∧ ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903))
    [(⟨13, "safe_head"⟩, none), (⟨9, "head"⟩, some ⟨1, [], .int⟩), (⟨0, "length"⟩, none)] [] [] true
    (.and (.pre ⟨9, "head"⟩ [(.var ⟨10, "l"⟩)] .init) (.forall_ .int .tt (.forall_ .store (.postOf ⟨9, "head"⟩ [(.var ⟨10, "l"⟩)] .init (.int (.tmp 0)) (.tmp 1)) (.post (.tmp 1) [(.int (.tmp 0))]))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl, rfl, head₉_gives⟩, rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨result, hres, h⟩ => .intro l₁₀ (.intro result (⟨rfl, hl, hres, h⟩)))
  kernel_show (((head₉_spec.pre [l₁₀] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (head₉_spec.post [l₁₀] (μ) (Value.int t0) (t1)) → (∃ (result : Int), (Value.int t0) = .int result ∧ ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, head₉_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `safe_head` meets its contract: every call of `safe_head` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem safe_head₁₃_correct : safe_head₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [safe_head₁₃_fn, head₉_fn, length₀_fn]) (.cons (.cons (.cons .nil length₀_body) head₉_body) safe_head₁₃_body) (by simp)

/-- The contract of `sum_to`. -/
def sum_to₂₃_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₄ : Int), arg0 = .int n₁₄ ∧ ((-4611686018427387904) ≤ n₁₄) ∧ (n₁₄ ≤ 4611686018427387903)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₄ : Int) (result : Int), arg0 = .int n₁₄ ∧ res = .int result ∧ ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903)
      | _, _, _, _ => False }

/-- `let sum_to n = ...`, without a contract: it gets the empty contract. Its proof
    says that `sum_to` doesn't fail on integers. -/
def sum_to₂₃_fn : RecFun where
  name := ⟨23, "sum_to"⟩
  recursive := false
  x := ⟨14, "n"⟩
  body := (.letin ⟨15, "s"⟩ (.ref 0 (.int 0)) (.letin ⟨22, "_"⟩ (.letin ⟨16, "%lo"⟩ (.int 1) (.letin ⟨17, "%hi"⟩ (.var ⟨14, "n"⟩) (.letrec ⟨18, "%for"⟩ ⟨19, "i"⟩ (.ite (.binop .le (.var ⟨19, "i"⟩) (.var ⟨17, "%hi"⟩)) (.letin ⟨21, "_"⟩ (.assign (.var ⟨15, "s"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.deref (.var ⟨15, "s"⟩)) (.var ⟨19, "i"⟩)) (.letin ⟨20, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.app (.var ⟨18, "%for"⟩) (.binop .add (.var ⟨19, "i"⟩) (.int 1)))) .unit) (.app (.var ⟨18, "%for"⟩) (.var ⟨16, "%lo"⟩))))) (.deref (.var ⟨15, "s"⟩))))
  ρ := [(⟨13, "safe_head"⟩, safe_head₁₃_fn.clos), (⟨9, "head"⟩, head₉_fn.clos), (⟨0, "length"⟩, length₀_fn.clos)]
  spec := sum_to₂₃_spec

/-- The result of `sum_to` is an integer. -/
theorem sum_to₂₃_gives : sum_to₂₃_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [sum_to₂₃_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `sum_to`. If the proof fails, write one by hand. -/
theorem sum_to₂₃_body : sum_to₂₃_fn.BodyOk .none [sum_to₂₃_fn, safe_head₁₃_fn, head₉_fn, length₀_fn] := by
  vc_unsupported

/-- `sum_to` meets its contract: every call of `sum_to` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum_to₂₃_correct : sum_to₂₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum_to₂₃_fn, safe_head₁₃_fn, head₉_fn, length₀_fn]) (.cons (.cons (.cons (.cons .nil length₀_body) head₉_body) safe_head₁₃_body) sum_to₂₃_body) (by simp)

/-- The contract of `fact`. -/
def fact₂₄_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₂₅ : Int), arg0 = .int n₂₅ ∧ ((-4611686018427387904) ≤ n₂₅) ∧ (n₂₅ ≤ 4611686018427387903) ∧ (n₂₅ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₂₅ : Int) (result₂₈ : Int), arg0 = .int n₂₅ ∧ res = .int result₂₈ ∧ ((-4611686018427387904) ≤ result₂₈) ∧ (result₂₈ ≤ 4611686018427387903)
      | _, _, _, _ => False }

/-- `let rec fact n = ...`, with its contract. -/
def fact₂₄_fn : RecFun where
  name := ⟨24, "fact"⟩
  recursive := true
  x := ⟨25, "n"⟩
  body := (.ite (.binop .le (.var ⟨25, "n"⟩) (.int 1)) (.int 1) (.letin ⟨-5, "%r"⟩ (.binop .mul (.var ⟨25, "n"⟩) (.app (.var ⟨24, "fact"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨25, "n"⟩) (.int 1)) (.letin ⟨26, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨27, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))
  ρ := [(⟨23, "sum_to"⟩, sum_to₂₃_fn.clos), (⟨13, "safe_head"⟩, safe_head₁₃_fn.clos), (⟨9, "head"⟩, head₉_fn.clos), (⟨0, "length"⟩, length₀_fn.clos)]
  spec := fact₂₄_spec

/-- The result of `fact` is an integer. -/
theorem fact₂₄_gives : fact₂₄_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [fact₂₄_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `fact`. If the proof fails, write one by hand. -/
theorem fact₂₄_body : fact₂₄_fn.BodyOk .none [fact₂₄_fn, sum_to₂₃_fn, safe_head₁₃_fn, head₉_fn, length₀_fn] := by
  intro va μ ⟨n₂₅, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨25, "n"⟩] [] [] []
    (fun (result₂₈_v : Value) (μ' : Store) => ∃ (result₂₈ : Int), result₂₈_v = .int result₂₈ ∧ ((-4611686018427387904) ≤ result₂₈) ∧ (result₂₈ ≤ 4611686018427387903))
    [(⟨24, "fact"⟩, some ⟨1, [], .int⟩), (⟨23, "sum_to"⟩, none), (⟨13, "safe_head"⟩, none), (⟨9, "head"⟩, none), (⟨0, "length"⟩, none)] [] [] true
    (.forall_ .int (.imp (.not (.le (.var ⟨25, "n"⟩) (.lit 1))) (.eq (.tmp 0) (.sub (.var ⟨25, "n"⟩) (.lit 1)))) (.and (.imp (.not (.le (.var ⟨25, "n"⟩) (.lit 1))) (.and (.le (.lit (-4611686018427387904)) (.tmp 0)) (.le (.tmp 0) (.lit 4611686018427387903)))) (.and (.imp (.not (.le (.var ⟨25, "n"⟩) (.lit 1))) (.pre ⟨24, "fact"⟩ [(.int (.tmp 0))] .init)) (.forall_ .int .tt (.forall_ .store (.imp (.not (.le (.var ⟨25, "n"⟩) (.lit 1))) (.postOf ⟨24, "fact"⟩ [(.int (.tmp 0))] .init (.int (.tmp 1)) (.tmp 2))) (.forall_ .int (.imp (.not (.le (.var ⟨25, "n"⟩) (.lit 1))) (.eq (.tmp 3) (.mul (.var ⟨25, "n"⟩) (.tmp 1)))) (.and (.imp (.not (.le (.var ⟨25, "n"⟩) (.lit 1))) (.and (.le (.lit (-4611686018427387904)) (.tmp 3)) (.le (.tmp 3) (.lit 4611686018427387903)))) (.forall_ .int (.and (.imp (.le (.var ⟨25, "n"⟩) (.lit 1)) (.eq (.tmp 4) (.lit 1))) (.imp (.not (.le (.var ⟨25, "n"⟩) (.lit 1))) (.eq (.tmp 4) (.tmp 3)))) (.forall_ .store (.and (.imp (.le (.var ⟨25, "n"⟩) (.lit 1)) (.seq (.tmp 5) .init)) (.imp (.not (.le (.var ⟨25, "n"⟩) (.lit 1))) (.seq (.tmp 5) (.tmp 2)))) (.post (.tmp 5) [(.int (.tmp 4))]))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl, rfl, fact₂₄_gives⟩, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨result₂₈, hres, h⟩ => .intro n₂₅ (.intro result₂₈ (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, ((¬ (n₂₅ ≤ (1 : Int))) → (t0 = (n₂₅ - (1 : Int)))) → (((¬ (n₂₅ ≤ (1 : Int))) → (((-4611686018427387904 : Int) ≤ t0) ∧ (t0 ≤ (4611686018427387903 : Int)))) ∧ (((¬ (n₂₅ ≤ (1 : Int))) → (fact₂₄_spec.pre [(Value.int t0)] (μ))) ∧ (∀ t1 : Int, True → (∀ t2 : Store, ((¬ (n₂₅ ≤ (1 : Int))) → (fact₂₄_spec.post [(Value.int t0)] (μ) (Value.int t1) (t2))) → (∀ t3 : Int, ((¬ (n₂₅ ≤ (1 : Int))) → (t3 = (n₂₅ * t1))) → (((¬ (n₂₅ ≤ (1 : Int))) → (((-4611686018427387904 : Int) ≤ t3) ∧ (t3 ≤ (4611686018427387903 : Int)))) ∧ (∀ t4 : Int, (((n₂₅ ≤ (1 : Int)) → (t4 = (1 : Int))) ∧ ((¬ (n₂₅ ≤ (1 : Int))) → (t4 = t3))) → (∀ t5 : Store, (((n₂₅ ≤ (1 : Int)) → (t5 = μ)) ∧ ((¬ (n₂₅ ≤ (1 : Int))) → (t5 = t2))) → (∃ (result₂₈ : Int), (Value.int t4) = .int result₂₈ ∧ ((-4611686018427387904) ≤ result₂₈) ∧ (result₂₈ ≤ 4611686018427387903))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, fact₂₄_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `fact` meets its contract: every call of `fact` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem fact₂₄_correct : fact₂₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [fact₂₄_fn, sum_to₂₃_fn, safe_head₁₃_fn, head₉_fn, length₀_fn]) (.cons (.cons (.cons (.cons (.cons .nil length₀_body) head₉_body) safe_head₁₃_body) sum_to₂₃_body) fact₂₄_body) (by simp)

/-- The proof obligation of the top-level expression `(let l = (1 :: (2 :: (3 :: []))) in (let _ = (let _ = (let %t7 = (fact 5) in (let %t6 = (let %t5 = (sum_to 4) in (let %t4 = (let %t3 = (safe_head []) in (let %t2 = (length l) in (let %r = (%t2 + %t3) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t4 + %t5) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t6 + %t7) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ()) in (let _ = (let _ = () in ()) in (if (97 <> 97) then (raise Failure) else ()))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [fact₂₄_fn, sum_to₂₃_fn, safe_head₁₃_fn, head₉_fn, length₀_fn] (.letin ⟨29, "l"⟩ (.cons (.int 1) (.cons (.int 2) (.cons (.int 3) .nil))) (.letin ⟨40, "_"⟩ (.letin ⟨39, "_"⟩ (.letin ⟨30, "%t7"⟩ (.app (.var ⟨24, "fact"⟩) (.int 5)) (.letin ⟨37, "%t6"⟩ (.letin ⟨31, "%t5"⟩ (.app (.var ⟨23, "sum_to"⟩) (.int 4)) (.letin ⟨35, "%t4"⟩ (.letin ⟨32, "%t3"⟩ (.app (.var ⟨13, "safe_head"⟩) .nil) (.letin ⟨33, "%t2"⟩ (.app (.var ⟨0, "length"⟩) (.var ⟨29, "l"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨33, "%t2"⟩) (.var ⟨32, "%t3"⟩)) (.letin ⟨34, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨35, "%t4"⟩) (.var ⟨31, "%t5"⟩)) (.letin ⟨36, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨37, "%t6"⟩) (.var ⟨30, "%t7"⟩)) (.letin ⟨38, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) .unit) (.letin ⟨42, "_"⟩ (.letin ⟨41, "_"⟩ .unit .unit) (.ite (.binop .ne (.int 97) (.int 97)) (.raise (.ctor ⟨43, "Failure"⟩ .unit)) .unit)))) (fun _ _ => True) [(⟨24, "fact"⟩, fact₂₄_fn.clos), (⟨23, "sum_to"⟩, sum_to₂₃_fn.clos), (⟨13, "safe_head"⟩, safe_head₁₃_fn.clos), (⟨9, "head"⟩, head₉_fn.clos), (⟨0, "length"⟩, length₀_fn.clos)] μ := by
  apply Vc.vc_body_unit [] [] [] [] (fun _ => True) [(⟨24, "fact"⟩, some ⟨1, [], .int⟩), (⟨23, "sum_to"⟩, some ⟨1, [], .int⟩), (⟨13, "safe_head"⟩, some ⟨1, [], .int⟩), (⟨9, "head"⟩, none), (⟨0, "length"⟩, some ⟨1, [], .int⟩)] [] []
    (.and (.pre ⟨24, "fact"⟩ [(.int (.lit 5))] .init) (.forall_ .int .tt (.forall_ .store (.postOf ⟨24, "fact"⟩ [(.int (.lit 5))] .init (.int (.tmp 0)) (.tmp 1)) (.forall_ .int (.eq (.tmp 2) (.tmp 0)) (.and (.pre ⟨23, "sum_to"⟩ [(.int (.lit 4))] (.tmp 1)) (.forall_ .int .tt (.forall_ .store (.postOf ⟨23, "sum_to"⟩ [(.int (.lit 4))] (.tmp 1) (.int (.tmp 3)) (.tmp 4)) (.forall_ .int (.eq (.tmp 5) (.tmp 3)) (.and (.pre ⟨13, "safe_head"⟩ [.nil] (.tmp 4)) (.forall_ .int .tt (.forall_ .store (.postOf ⟨13, "safe_head"⟩ [.nil] (.tmp 4) (.int (.tmp 6)) (.tmp 7)) (.forall_ .int (.eq (.tmp 8) (.tmp 6)) (.and (.pre ⟨0, "length"⟩ [(.cons (.int (.lit 1)) (.cons (.int (.lit 2)) (.cons (.int (.lit 3)) .nil)))] (.tmp 7)) (.forall_ .int .tt (.forall_ .store (.postOf ⟨0, "length"⟩ [(.cons (.int (.lit 1)) (.cons (.int (.lit 2)) (.cons (.int (.lit 3)) .nil)))] (.tmp 7) (.int (.tmp 9)) (.tmp 10)) (.forall_ .int (.eq (.tmp 11) (.tmp 9)) (.forall_ .int (.eq (.tmp 12) (.add (.tmp 11) (.tmp 8))) (.and (.and (.le (.lit (-4611686018427387904)) (.tmp 12)) (.le (.tmp 12) (.lit 4611686018427387903))) (.forall_ .int (.eq (.tmp 13) (.tmp 12)) (.forall_ .int (.eq (.tmp 14) (.add (.tmp 13) (.tmp 5))) (.and (.and (.le (.lit (-4611686018427387904)) (.tmp 14)) (.le (.tmp 14) (.lit 4611686018427387903))) (.forall_ .int (.eq (.tmp 15) (.tmp 14)) (.forall_ .int (.eq (.tmp 16) (.add (.tmp 15) (.tmp 2))) (.and (.and (.le (.lit (-4611686018427387904)) (.tmp 16)) (.le (.tmp 16) (.lit 4611686018427387903))) (.forall_ .int (.eq (.tmp 17) (.tmp 16)) (.post (.tmp 10) []))))))))))))))))))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl, rfl, fact₂₄_gives⟩, rfl, ⟨rfl, rfl, rfl, sum_to₂₃_gives⟩, rfl, ⟨rfl, rfl, rfl, safe_head₁₃_gives⟩, rfl, trivial, rfl, ⟨rfl, rfl, rfl, length₀_gives⟩, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((fact₂₄_spec.pre [(Value.int (5 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (fact₂₄_spec.post [(Value.int (5 : Int))] (μ) (Value.int t0) (t1)) → (∀ t2 : Int, (t2 = t0) → ((sum_to₂₃_spec.pre [(Value.int (4 : Int))] (t1)) ∧ (∀ t3 : Int, True → (∀ t4 : Store, (sum_to₂₃_spec.post [(Value.int (4 : Int))] (t1) (Value.int t3) (t4)) → (∀ t5 : Int, (t5 = t3) → ((safe_head₁₃_spec.pre [Value.nil] (t4)) ∧ (∀ t6 : Int, True → (∀ t7 : Store, (safe_head₁₃_spec.post [Value.nil] (t4) (Value.int t6) (t7)) → (∀ t8 : Int, (t8 = t6) → ((length₀_spec.pre [(Value.cons (Value.int (1 : Int)) (Value.cons (Value.int (2 : Int)) (Value.cons (Value.int (3 : Int)) Value.nil)))] (t7)) ∧ (∀ t9 : Int, True → (∀ t10 : Store, (length₀_spec.post [(Value.cons (Value.int (1 : Int)) (Value.cons (Value.int (2 : Int)) (Value.cons (Value.int (3 : Int)) Value.nil)))] (t7) (Value.int t9) (t10)) → (∀ t11 : Int, (t11 = t9) → (∀ t12 : Int, (t12 = (t11 + t8)) → ((((-4611686018427387904 : Int) ≤ t12) ∧ (t12 ≤ (4611686018427387903 : Int))) ∧ (∀ t13 : Int, (t13 = t12) → (∀ t14 : Int, (t14 = (t13 + t5)) → ((((-4611686018427387904 : Int) ≤ t14) ∧ (t14 ≤ (4611686018427387903 : Int))) ∧ (∀ t15 : Int, (t15 = t14) → (∀ t16 : Int, (t16 = (t15 + t2)) → ((((-4611686018427387904 : Int) ≤ t16) ∧ (t16 ≤ (4611686018427387903 : Int))) ∧ (∀ t17 : Int, (t17 = t16) → True)))))))))))))))))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, fact₂₄_spec, sum_to₂₃_spec, safe_head₁₃_spec, length₀_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let l = (1 :: (2 :: (3 :: []))) in (let _ = (let _ = (let %t7 = (fact 5) in (let %t6 = (let %t5 = (sum_to 4) in (let %t4 = (let %t3 = (safe_head []) in (let %t2 = (length l) in (let %r = (%t2 + %t3) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t4 + %t5) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t6 + %t7) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ()) in (let _ = (let _ = () in ()) in (if (97 <> 97) then (raise Failure) else ()))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨29, "l"⟩ (.cons (.int 1) (.cons (.int 2) (.cons (.int 3) .nil))) (.letin ⟨40, "_"⟩ (.letin ⟨39, "_"⟩ (.letin ⟨30, "%t7"⟩ (.app (.var ⟨24, "fact"⟩) (.int 5)) (.letin ⟨37, "%t6"⟩ (.letin ⟨31, "%t5"⟩ (.app (.var ⟨23, "sum_to"⟩) (.int 4)) (.letin ⟨35, "%t4"⟩ (.letin ⟨32, "%t3"⟩ (.app (.var ⟨13, "safe_head"⟩) .nil) (.letin ⟨33, "%t2"⟩ (.app (.var ⟨0, "length"⟩) (.var ⟨29, "l"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨33, "%t2"⟩) (.var ⟨32, "%t3"⟩)) (.letin ⟨34, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨35, "%t4"⟩) (.var ⟨31, "%t5"⟩)) (.letin ⟨36, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨37, "%t6"⟩) (.var ⟨30, "%t7"⟩)) (.letin ⟨38, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) .unit) (.letin ⟨42, "_"⟩ (.letin ⟨41, "_"⟩ .unit .unit) (.ite (.binop .ne (.int 97) (.int 97)) (.raise (.ctor ⟨43, "Failure"⟩ .unit)) .unit)))) (fun _ _ => True) [(⟨24, "fact"⟩, fact₂₄_fn.clos), (⟨23, "sum_to"⟩, sum_to₂₃_fn.clos), (⟨13, "safe_head"⟩, safe_head₁₃_fn.clos), (⟨9, "head"⟩, head₉_fn.clos), (⟨0, "length"⟩, length₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [fact₂₄_fn, sum_to₂₃_fn, safe_head₁₃_fn, head₉_fn, length₀_fn]) (.cons (.cons (.cons (.cons (.cons .nil length₀_body) head₉_body) safe_head₁₃_body) sum_to₂₃_body) fact₂₄_body) (top1_wp μ)
