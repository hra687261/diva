import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let rec length %t1 = ...`, without a contract: it gets the empty contract. Its proof
    says that `length` doesn't fail on integers. -/
def length₀_fn : RecFun where
  name := ⟨0, "length"⟩
  recursive := true
  x := ⟨1, "%t1"⟩
  body := (.matchList (.var ⟨1, "%t1"⟩) (.int 0) ⟨2, "_"⟩ ⟨3, "t"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨0, "length"⟩) (.var ⟨3, "t"⟩))) (.letin ⟨4, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ («%t1₁» : Diva.Value), arg0 = «%t1₁» ∧ («%t1₁».isProperList = true ∧ «%t1₁».allInts = true) ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ («%t1₁» : Diva.Value) (result : Int), arg0 = «%t1₁» ∧ («%t1₁».isProperList = true ∧ «%t1₁».allInts = true) ∧ res = .int result ∧ ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903)
      | _, _, _, _ => False }

/-- The contract of `length` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def length₀_ispec : Vc.IntSpec where
  pre := fun
    | [«%t1₁»] => ((«%t1₁».isProperList = true ∧ «%t1₁».allInts = true)) ∧ True
    | _ => False
  post := fun
    | [«%t1₁», .int result] => ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903)
    | _ => False

/-- `length₀_ispec` says what the contract of `length` says. -/
theorem length₀_link : length₀_ispec.Link length₀_fn.spec := by
  constructor
  · intro vs _ h
    simp only [length₀_ispec] at h
    split at h
    · obtain ⟨hl0, h⟩ := h
      exact ⟨_, rfl, hl0, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [length₀_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, _, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of `length`. If the proof fails, write one by hand. -/
theorem length₀_body : length₀_fn.BodyOk .none [length₀_fn] := by
  intro va μ ⟨«%t1₁», hva, hl, hpre⟩
  subst va
  apply Vc.vc_body [] [⟨1, "%t1"⟩] []
    (fun result : Int => ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903))
    [(⟨0, "length"⟩, some 1)] [some length₀_ispec] [] []
    (.and (.isList (.var ⟨1, "%t1"⟩)) (.forallVal .tt (.forallVal (.imp (.not (.veq (.var ⟨1, "%t1"⟩) .nil)) (.veq (.var ⟨1, "%t1"⟩) (.cons (.tmp 0) (.tmp 1)))) (.and (.imp (.not (.veq (.var ⟨1, "%t1"⟩) .nil)) (.app 1 [(.tmp 1)])) (.forallInt (.imp (.not (.veq (.var ⟨1, "%t1"⟩) .nil)) (.app 2 [(.tmp 1), (.int (.tmp 2))])) (.forallInt (.imp (.not (.veq (.var ⟨1, "%t1"⟩) .nil)) (.eq (.tmp 3) (.add (.lit 1) (.tmp 2)))) (.and (.imp (.not (.veq (.var ⟨1, "%t1"⟩) .nil)) (.and (.le (.lit (-4611686018427387904)) (.tmp 3)) (.le (.tmp 3) (.lit 4611686018427387903)))) (.forallInt (.and (.imp (.veq (.var ⟨1, "%t1"⟩) .nil) (.eq (.tmp 4) (.lit 0))) (.imp (.not (.veq (.var ⟨1, "%t1"⟩) .nil)) (.eq (.tmp 4) (.tmp 3)))) (.app 0 [(.int (.tmp 4))])))))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨length₀_link, trivial⟩) trivial
    (fun r _ h => .intro «%t1₁» (.intro r (⟨rfl, hl, rfl, h⟩)))
  kernel_show (((Value.isProperList «%t1₁» = true) ∧ (∀ t0 : Value, True → (∀ t1 : Value, ((¬ («%t1₁» = Value.nil)) → («%t1₁» = (Value.cons t0 t1))) → (((¬ («%t1₁» = Value.nil)) → (((t1.isProperList = true ∧ t1.allInts = true)) ∧ True)) ∧ (∀ t2 : Int, ((¬ («%t1₁» = Value.nil)) → (((-4611686018427387904) ≤ t2) ∧ (t2 ≤ 4611686018427387903))) → (∀ t3 : Int, ((¬ («%t1₁» = Value.nil)) → (t3 = ((1 : Int) + t2))) → (((¬ («%t1₁» = Value.nil)) → (((-4611686018427387904 : Int) ≤ t3) ∧ (t3 ≤ (4611686018427387903 : Int)))) ∧ (∀ t4 : Int, (((«%t1₁» = Value.nil) → (t4 = (0 : Int))) ∧ ((¬ («%t1₁» = Value.nil)) → (t4 = t3))) → (((-4611686018427387904) ≤ t4) ∧ (t4 ≤ 4611686018427387903)))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `length` meets its contract: every call of `length` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem length₀_correct : length₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [length₀_fn]) (.cons .nil length₀_body) (by simp)

/-- `let head l = ...`, without a contract: it gets the empty contract. Its proof
    says that `head` doesn't fail on integers. -/
def head₉_fn : RecFun where
  name := ⟨9, "head"⟩
  recursive := false
  x := ⟨5, "l"⟩
  body := (.matchList (.var ⟨5, "l"⟩) (.raise (.ctor ⟨6, "Empty"⟩ .unit)) ⟨7, "x"⟩ ⟨8, "_"⟩ (.var ⟨7, "x"⟩))
  ρ := [(⟨0, "length"⟩, length₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (l₅ : Diva.Value), arg0 = l₅ ∧ l₅.isProperList = true ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (l₅ : Diva.Value) (result : Int), arg0 = l₅ ∧ l₅.isProperList = true ∧ res = .int result ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `head`. If the proof fails, write one by hand. -/
theorem head₉_body : head₉_fn.BodyOk .none [head₉_fn, length₀_fn] := by
  intro va μ ⟨l₅, hva, hl, hpre⟩
  subst va
  apply Vc.vc_body [] [⟨5, "l"⟩] []
    (fun result : Int => True)
    [(⟨9, "head"⟩, none), (⟨0, "length"⟩, none)] [none, none] [] []
    (.and (.isList (.var ⟨5, "l"⟩)) (.and (.not (.veq (.var ⟨5, "l"⟩) .nil)) (.forallVal .tt (.forallVal (.imp (.not (.veq (.var ⟨5, "l"⟩) .nil)) (.veq (.var ⟨5, "l"⟩) (.cons (.tmp 0) (.tmp 1)))) (.and (.isInt (.tmp 0)) (.forallInt (.veq (.tmp 0) (.int (.tmp 2))) (.app 0 [(.int (.tmp 2))])))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro l₅ (.intro r (⟨rfl, hl, rfl, h⟩)))
  kernel_show (((Value.isProperList l₅ = true) ∧ ((¬ (l₅ = Value.nil)) ∧ (∀ t0 : Value, True → (∀ t1 : Value, ((¬ (l₅ = Value.nil)) → (l₅ = (Value.cons t0 t1))) → ((Value.isInt t0 = true) ∧ (∀ t2 : Int, (t0 = (Value.int t2)) → (True))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `head` meets its contract: every call of `head` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem head₉_correct : head₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [head₉_fn, length₀_fn]) (.cons (.cons .nil length₀_body) head₉_body) (by simp)

/-- `let safe_head l = ...`, without a contract: it gets the empty contract. Its proof
    says that `safe_head` doesn't fail on integers. -/
def safe_head₁₃_fn : RecFun where
  name := ⟨13, "safe_head"⟩
  recursive := false
  x := ⟨10, "l"⟩
  body := (.tryw (.app (.var ⟨9, "head"⟩) (.var ⟨10, "l"⟩)) ⟨11, "%exn"⟩ (.ctorCase (.var ⟨11, "%exn"⟩) ⟨6, "Empty"⟩ ⟨12, "_"⟩ (.int 0) (.raise (.var ⟨11, "%exn"⟩))))
  ρ := [(⟨9, "head"⟩, head₉_fn.clos), (⟨0, "length"⟩, length₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (l₁₀ : Diva.Value), arg0 = l₁₀ ∧ (l₁₀.isProperList = true ∧ l₁₀.allInts = true) ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (l₁₀ : Diva.Value) (result : Int), arg0 = l₁₀ ∧ (l₁₀.isProperList = true ∧ l₁₀.allInts = true) ∧ res = .int result ∧ ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903)
      | _, _, _, _ => False }

/-- The contract of `head` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def head₉_ispec : Vc.IntSpec where
  pre := fun
    | [l₅] => (l₅.isProperList = true) ∧ True
    | _ => False
  post := fun
    | [l₅, .int result] => True
    | _ => False

/-- `head₉_ispec` says what the contract of `head` says. -/
theorem head₉_link : head₉_ispec.Link head₉_fn.spec := by
  constructor
  · intro vs _ h
    simp only [head₉_ispec] at h
    split at h
    · obtain ⟨hl0, h⟩ := h
      exact ⟨_, rfl, hl0, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [head₉_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, _, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of `safe_head`. If the proof fails, write one by hand. -/
theorem safe_head₁₃_body : safe_head₁₃_fn.BodyOk .none [safe_head₁₃_fn, head₉_fn, length₀_fn] := by
  intro va μ ⟨l₁₀, hva, hl, hpre⟩
  subst va
  apply Vc.vc_body [] [⟨10, "l"⟩] []
    (fun result : Int => ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903))
    [(⟨13, "safe_head"⟩, none), (⟨9, "head"⟩, some 1), (⟨0, "length"⟩, none)] [none, some head₉_ispec, none] [] []
    (.and (.app 3 [(.var ⟨10, "l"⟩)]) (.forallInt (.app 4 [(.var ⟨10, "l"⟩), (.int (.tmp 0))]) (.app 0 [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, rfl, trivial, trivial⟩) (by exact ⟨trivial, head₉_link, trivial, trivial⟩) trivial
    (fun r _ h => .intro l₁₀ (.intro r (⟨rfl, hl, rfl, h⟩)))
  kernel_show ((((l₁₀.isProperList = true) ∧ True) ∧ (∀ t0 : Int, (True) → (((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903)))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `safe_head` meets its contract: every call of `safe_head` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem safe_head₁₃_correct : safe_head₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [safe_head₁₃_fn, head₉_fn, length₀_fn]) (.cons (.cons (.cons .nil length₀_body) head₉_body) safe_head₁₃_body) (by simp)

/-- `let sum_to n = ...`, without a contract: it gets the empty contract. Its proof
    says that `sum_to` doesn't fail on integers. -/
def sum_to₂₃_fn : RecFun where
  name := ⟨23, "sum_to"⟩
  recursive := false
  x := ⟨14, "n"⟩
  body := (.letin ⟨15, "s"⟩ (.ref 0 (.int 0)) (.letin ⟨22, "_"⟩ (.letin ⟨16, "%lo"⟩ (.int 1) (.letin ⟨17, "%hi"⟩ (.var ⟨14, "n"⟩) (.letrec ⟨18, "%for"⟩ ⟨19, "i"⟩ (.ite (.binop .le (.var ⟨19, "i"⟩) (.var ⟨17, "%hi"⟩)) (.letin ⟨21, "_"⟩ (.assign (.var ⟨15, "s"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.deref (.var ⟨15, "s"⟩)) (.var ⟨19, "i"⟩)) (.letin ⟨20, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.app (.var ⟨18, "%for"⟩) (.binop .add (.var ⟨19, "i"⟩) (.int 1)))) .unit) (.app (.var ⟨18, "%for"⟩) (.var ⟨16, "%lo"⟩))))) (.deref (.var ⟨15, "s"⟩))))
  ρ := [(⟨13, "safe_head"⟩, safe_head₁₃_fn.clos), (⟨9, "head"⟩, head₉_fn.clos), (⟨0, "length"⟩, length₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₄ : Int), arg0 = .int n₁₄ ∧ ((-4611686018427387904) ≤ n₁₄) ∧ (n₁₄ ≤ 4611686018427387903)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₄ : Int) (result : Int), arg0 = .int n₁₄ ∧ res = .int result ∧ ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903)
      | _, _, _, _ => False }

/-- The proof obligation of `sum_to`. If the proof fails, write one by hand. -/
theorem sum_to₂₃_body : sum_to₂₃_fn.BodyOk .none [sum_to₂₃_fn, safe_head₁₃_fn, head₉_fn, length₀_fn] := by
  intro va μ ⟨n₁₄, hva, hpre⟩
  subst hva
  simp [sum_to₂₃_fn, safe_head₁₃_fn, head₉_fn, length₀_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `sum_to` meets its contract: every call of `sum_to` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum_to₂₃_correct : sum_to₂₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum_to₂₃_fn, safe_head₁₃_fn, head₉_fn, length₀_fn]) (.cons (.cons (.cons (.cons .nil length₀_body) head₉_body) safe_head₁₃_body) sum_to₂₃_body) (by simp)

/-- `let rec fact n = ...`, with its contract. -/
def fact₂₄_fn : RecFun where
  name := ⟨24, "fact"⟩
  recursive := true
  x := ⟨25, "n"⟩
  body := (.ite (.binop .le (.var ⟨25, "n"⟩) (.int 1)) (.int 1) (.letin ⟨-5, "%r"⟩ (.binop .mul (.var ⟨25, "n"⟩) (.app (.var ⟨24, "fact"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨25, "n"⟩) (.int 1)) (.letin ⟨26, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨27, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))
  ρ := [(⟨23, "sum_to"⟩, sum_to₂₃_fn.clos), (⟨13, "safe_head"⟩, safe_head₁₃_fn.clos), (⟨9, "head"⟩, head₉_fn.clos), (⟨0, "length"⟩, length₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₂₅ : Int), arg0 = .int n₂₅ ∧ ((-4611686018427387904) ≤ n₂₅) ∧ (n₂₅ ≤ 4611686018427387903) ∧ (n₂₅ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₂₅ : Int) (result₂₈ : Int), arg0 = .int n₂₅ ∧ res = .int result₂₈ ∧ ((-4611686018427387904) ≤ result₂₈) ∧ (result₂₈ ≤ 4611686018427387903)
      | _, _, _, _ => False }

/-- The contract of `fact` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def fact₂₄_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₂₅] => ((-4611686018427387904) ≤ n₂₅) ∧ (n₂₅ ≤ 4611686018427387903) ∧ (n₂₅ ≥ 0)
    | _ => False
  post := fun
    | [.int n₂₅, .int result₂₈] => ((-4611686018427387904) ≤ result₂₈) ∧ (result₂₈ ≤ 4611686018427387903)
    | _ => False

/-- `fact₂₄_ispec` says what the contract of `fact` says. -/
theorem fact₂₄_link : fact₂₄_ispec.Link fact₂₄_fn.spec := by
  constructor
  · intro vs _ h
    simp only [fact₂₄_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [fact₂₄_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of `fact`. If the proof fails, write one by hand. -/
theorem fact₂₄_body : fact₂₄_fn.BodyOk .none [fact₂₄_fn, sum_to₂₃_fn, safe_head₁₃_fn, head₉_fn, length₀_fn] := by
  intro va μ ⟨n₂₅, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨25, "n"⟩] [] []
    (fun result₂₈ : Int => ((-4611686018427387904) ≤ result₂₈) ∧ (result₂₈ ≤ 4611686018427387903))
    [(⟨24, "fact"⟩, some 1), (⟨23, "sum_to"⟩, none), (⟨13, "safe_head"⟩, none), (⟨9, "head"⟩, none), (⟨0, "length"⟩, none)] [some fact₂₄_ispec, none, none, none, none] [] []
    (.forallInt (.imp (.not (.le (.var ⟨25, "n"⟩) (.lit 1))) (.eq (.tmp 0) (.sub (.var ⟨25, "n"⟩) (.lit 1)))) (.and (.imp (.not (.le (.var ⟨25, "n"⟩) (.lit 1))) (.and (.le (.lit (-4611686018427387904)) (.tmp 0)) (.le (.tmp 0) (.lit 4611686018427387903)))) (.and (.imp (.not (.le (.var ⟨25, "n"⟩) (.lit 1))) (.app 1 [(.int (.tmp 0))])) (.forallInt (.imp (.not (.le (.var ⟨25, "n"⟩) (.lit 1))) (.app 2 [(.int (.tmp 0)), (.int (.tmp 1))])) (.forallInt (.imp (.not (.le (.var ⟨25, "n"⟩) (.lit 1))) (.eq (.tmp 2) (.mul (.var ⟨25, "n"⟩) (.tmp 1)))) (.and (.imp (.not (.le (.var ⟨25, "n"⟩) (.lit 1))) (.and (.le (.lit (-4611686018427387904)) (.tmp 2)) (.le (.tmp 2) (.lit 4611686018427387903)))) (.forallInt (.and (.imp (.le (.var ⟨25, "n"⟩) (.lit 1)) (.eq (.tmp 3) (.lit 1))) (.imp (.not (.le (.var ⟨25, "n"⟩) (.lit 1))) (.eq (.tmp 3) (.tmp 2)))) (.app 0 [(.int (.tmp 3))]))))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨fact₂₄_link, trivial, trivial, trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro n₂₅ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, ((¬ (n₂₅ ≤ (1 : Int))) → (t0 = (n₂₅ - (1 : Int)))) → (((¬ (n₂₅ ≤ (1 : Int))) → (((-4611686018427387904 : Int) ≤ t0) ∧ (t0 ≤ (4611686018427387903 : Int)))) ∧ (((¬ (n₂₅ ≤ (1 : Int))) → (((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903) ∧ (t0 ≥ 0))) ∧ (∀ t1 : Int, ((¬ (n₂₅ ≤ (1 : Int))) → (((-4611686018427387904) ≤ t1) ∧ (t1 ≤ 4611686018427387903))) → (∀ t2 : Int, ((¬ (n₂₅ ≤ (1 : Int))) → (t2 = (n₂₅ * t1))) → (((¬ (n₂₅ ≤ (1 : Int))) → (((-4611686018427387904 : Int) ≤ t2) ∧ (t2 ≤ (4611686018427387903 : Int)))) ∧ (∀ t3 : Int, (((n₂₅ ≤ (1 : Int)) → (t3 = (1 : Int))) ∧ ((¬ (n₂₅ ≤ (1 : Int))) → (t3 = t2))) → (((-4611686018427387904) ≤ t3) ∧ (t3 ≤ 4611686018427387903))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `fact` meets its contract: every call of `fact` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem fact₂₄_correct : fact₂₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [fact₂₄_fn, sum_to₂₃_fn, safe_head₁₃_fn, head₉_fn, length₀_fn]) (.cons (.cons (.cons (.cons (.cons .nil length₀_body) head₉_body) safe_head₁₃_body) sum_to₂₃_body) fact₂₄_body) (by simp)

/-- The contract of `sum_to` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def sum_to₂₃_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₁₄] => ((-4611686018427387904) ≤ n₁₄) ∧ (n₁₄ ≤ 4611686018427387903)
    | _ => False
  post := fun
    | [.int n₁₄, .int result] => ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903)
    | _ => False

/-- `sum_to₂₃_ispec` says what the contract of `sum_to` says. -/
theorem sum_to₂₃_link : sum_to₂₃_ispec.Link sum_to₂₃_fn.spec := by
  constructor
  · intro vs _ h
    simp only [sum_to₂₃_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [sum_to₂₃_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `safe_head` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def safe_head₁₃_ispec : Vc.IntSpec where
  pre := fun
    | [l₁₀] => ((l₁₀.isProperList = true ∧ l₁₀.allInts = true)) ∧ True
    | _ => False
  post := fun
    | [l₁₀, .int result] => ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903)
    | _ => False

/-- `safe_head₁₃_ispec` says what the contract of `safe_head` says. -/
theorem safe_head₁₃_link : safe_head₁₃_ispec.Link safe_head₁₃_fn.spec := by
  constructor
  · intro vs _ h
    simp only [safe_head₁₃_ispec] at h
    split at h
    · obtain ⟨hl0, h⟩ := h
      exact ⟨_, rfl, hl0, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [safe_head₁₃_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, _, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(let l = (1 :: (2 :: (3 :: []))) in (let _ = (let _ = (let %t7 = (fact 5) in (let %t6 = (let %t5 = (sum_to 4) in (let %t4 = (let %t3 = (safe_head []) in (let %t2 = (length l) in (let %r = (%t2 + %t3) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t4 + %t5) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t6 + %t7) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ()) in (let _ = (let _ = () in ()) in (if (97 <> 97) then (raise Failure) else ()))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [fact₂₄_fn, sum_to₂₃_fn, safe_head₁₃_fn, head₉_fn, length₀_fn] (.letin ⟨29, "l"⟩ (.cons (.int 1) (.cons (.int 2) (.cons (.int 3) .nil))) (.letin ⟨40, "_"⟩ (.letin ⟨39, "_"⟩ (.letin ⟨30, "%t7"⟩ (.app (.var ⟨24, "fact"⟩) (.int 5)) (.letin ⟨37, "%t6"⟩ (.letin ⟨31, "%t5"⟩ (.app (.var ⟨23, "sum_to"⟩) (.int 4)) (.letin ⟨35, "%t4"⟩ (.letin ⟨32, "%t3"⟩ (.app (.var ⟨13, "safe_head"⟩) .nil) (.letin ⟨33, "%t2"⟩ (.app (.var ⟨0, "length"⟩) (.var ⟨29, "l"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨33, "%t2"⟩) (.var ⟨32, "%t3"⟩)) (.letin ⟨34, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨35, "%t4"⟩) (.var ⟨31, "%t5"⟩)) (.letin ⟨36, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨37, "%t6"⟩) (.var ⟨30, "%t7"⟩)) (.letin ⟨38, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) .unit) (.letin ⟨42, "_"⟩ (.letin ⟨41, "_"⟩ .unit .unit) (.ite (.binop .ne (.int 97) (.int 97)) (.raise (.ctor ⟨43, "Failure"⟩ .unit)) .unit)))) (fun _ _ => True) [(⟨24, "fact"⟩, fact₂₄_fn.clos), (⟨23, "sum_to"⟩, sum_to₂₃_fn.clos), (⟨13, "safe_head"⟩, safe_head₁₃_fn.clos), (⟨9, "head"⟩, head₉_fn.clos), (⟨0, "length"⟩, length₀_fn.clos)] μ := by
  apply Vc.vc_top [(⟨24, "fact"⟩, some 1), (⟨23, "sum_to"⟩, some 1), (⟨13, "safe_head"⟩, some 1), (⟨9, "head"⟩, none), (⟨0, "length"⟩, some 1)] [some fact₂₄_ispec, some sum_to₂₃_ispec, some safe_head₁₃_ispec, none, some length₀_ispec]
    (.and (.app 1 [(.int (.lit 5))]) (.forallInt (.app 2 [(.int (.lit 5)), (.int (.tmp 0))]) (.forallInt (.eq (.tmp 1) (.tmp 0)) (.and (.app 3 [(.int (.lit 4))]) (.forallInt (.app 4 [(.int (.lit 4)), (.int (.tmp 2))]) (.forallInt (.eq (.tmp 3) (.tmp 2)) (.and (.app 5 [.nil]) (.forallInt (.app 6 [.nil, (.int (.tmp 4))]) (.forallInt (.eq (.tmp 5) (.tmp 4)) (.and (.app 9 [(.cons (.int (.lit 1)) (.cons (.int (.lit 2)) (.cons (.int (.lit 3)) .nil)))]) (.forallInt (.app 10 [(.cons (.int (.lit 1)) (.cons (.int (.lit 2)) (.cons (.int (.lit 3)) .nil))), (.int (.tmp 6))]) (.forallInt (.eq (.tmp 7) (.tmp 6)) (.forallInt (.eq (.tmp 8) (.add (.tmp 7) (.tmp 5))) (.and (.and (.le (.lit (-4611686018427387904)) (.tmp 8)) (.le (.tmp 8) (.lit 4611686018427387903))) (.forallInt (.eq (.tmp 9) (.tmp 8)) (.forallInt (.eq (.tmp 10) (.add (.tmp 9) (.tmp 3))) (.and (.and (.le (.lit (-4611686018427387904)) (.tmp 10)) (.le (.tmp 10) (.lit 4611686018427387903))) (.forallInt (.eq (.tmp 11) (.tmp 10)) (.forallInt (.eq (.tmp 12) (.add (.tmp 11) (.tmp 1))) (.and (.le (.lit (-4611686018427387904)) (.tmp 12)) (.le (.tmp 12) (.lit 4611686018427387903))))))))))))))))))))))
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, trivial, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨fact₂₄_link, sum_to₂₃_link, safe_head₁₃_link, trivial, length₀_link, trivial⟩) (fun _ _ => trivial)
  kernel_show ((((-4611686018427387904) ≤ (5 : Int)) ∧ ((5 : Int) ≤ 4611686018427387903) ∧ ((5 : Int) ≥ 0)) ∧ (∀ t0 : Int, (((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903)) → (∀ t1 : Int, (t1 = t0) → ((((-4611686018427387904) ≤ (4 : Int)) ∧ ((4 : Int) ≤ 4611686018427387903)) ∧ (∀ t2 : Int, (((-4611686018427387904) ≤ t2) ∧ (t2 ≤ 4611686018427387903)) → (∀ t3 : Int, (t3 = t2) → ((((Value.nil.isProperList = true ∧ Value.nil.allInts = true)) ∧ True) ∧ (∀ t4 : Int, (((-4611686018427387904) ≤ t4) ∧ (t4 ≤ 4611686018427387903)) → (∀ t5 : Int, (t5 = t4) → (((((Value.cons (Value.int (1 : Int)) (Value.cons (Value.int (2 : Int)) (Value.cons (Value.int (3 : Int)) Value.nil))).isProperList = true ∧ (Value.cons (Value.int (1 : Int)) (Value.cons (Value.int (2 : Int)) (Value.cons (Value.int (3 : Int)) Value.nil))).allInts = true)) ∧ True) ∧ (∀ t6 : Int, (((-4611686018427387904) ≤ t6) ∧ (t6 ≤ 4611686018427387903)) → (∀ t7 : Int, (t7 = t6) → (∀ t8 : Int, (t8 = (t7 + t5)) → ((((-4611686018427387904 : Int) ≤ t8) ∧ (t8 ≤ (4611686018427387903 : Int))) ∧ (∀ t9 : Int, (t9 = t8) → (∀ t10 : Int, (t10 = (t9 + t3)) → ((((-4611686018427387904 : Int) ≤ t10) ∧ (t10 ≤ (4611686018427387903 : Int))) ∧ (∀ t11 : Int, (t11 = t10) → (∀ t12 : Int, (t12 = (t11 + t1)) → (((-4611686018427387904 : Int) ≤ t12) ∧ (t12 ≤ (4611686018427387903 : Int))))))))))))))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let l = (1 :: (2 :: (3 :: []))) in (let _ = (let _ = (let %t7 = (fact 5) in (let %t6 = (let %t5 = (sum_to 4) in (let %t4 = (let %t3 = (safe_head []) in (let %t2 = (length l) in (let %r = (%t2 + %t3) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t4 + %t5) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t6 + %t7) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ()) in (let _ = (let _ = () in ()) in (if (97 <> 97) then (raise Failure) else ()))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨29, "l"⟩ (.cons (.int 1) (.cons (.int 2) (.cons (.int 3) .nil))) (.letin ⟨40, "_"⟩ (.letin ⟨39, "_"⟩ (.letin ⟨30, "%t7"⟩ (.app (.var ⟨24, "fact"⟩) (.int 5)) (.letin ⟨37, "%t6"⟩ (.letin ⟨31, "%t5"⟩ (.app (.var ⟨23, "sum_to"⟩) (.int 4)) (.letin ⟨35, "%t4"⟩ (.letin ⟨32, "%t3"⟩ (.app (.var ⟨13, "safe_head"⟩) .nil) (.letin ⟨33, "%t2"⟩ (.app (.var ⟨0, "length"⟩) (.var ⟨29, "l"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨33, "%t2"⟩) (.var ⟨32, "%t3"⟩)) (.letin ⟨34, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨35, "%t4"⟩) (.var ⟨31, "%t5"⟩)) (.letin ⟨36, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨37, "%t6"⟩) (.var ⟨30, "%t7"⟩)) (.letin ⟨38, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) .unit) (.letin ⟨42, "_"⟩ (.letin ⟨41, "_"⟩ .unit .unit) (.ite (.binop .ne (.int 97) (.int 97)) (.raise (.ctor ⟨43, "Failure"⟩ .unit)) .unit)))) (fun _ _ => True) [(⟨24, "fact"⟩, fact₂₄_fn.clos), (⟨23, "sum_to"⟩, sum_to₂₃_fn.clos), (⟨13, "safe_head"⟩, safe_head₁₃_fn.clos), (⟨9, "head"⟩, head₉_fn.clos), (⟨0, "length"⟩, length₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [fact₂₄_fn, sum_to₂₃_fn, safe_head₁₃_fn, head₉_fn, length₀_fn]) (.cons (.cons (.cons (.cons (.cons .nil length₀_body) head₉_body) safe_head₁₃_body) sum_to₂₃_body) fact₂₄_body) (top1_wp μ)
