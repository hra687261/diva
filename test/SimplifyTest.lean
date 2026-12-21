import Diva.Verify.Simplify

/-! Tests of `Formula.simplify`: `True` and `False` disappear. -/

namespace SimplifyTest

open Diva Formula

private def x : Var := ⟨0, "x"⟩
/-- `x < 0`. -/
private def neg : Formula := .lt (.var x) (.lit 0)

-- `True ∧ p` and `p ∧ True` are `p`
#guard simplify (.and .tt (.and neg .tt)) == neg
-- `False ∧ p` is `False`, `True ∨ p` is `True`
#guard simplify (.and neg .ff) == .ff
#guard simplify (.or neg .tt) == .tt
-- `p → True` is `True`, `True → p` is `p`, `p → False` is `¬ p`
#guard simplify (.imp neg .tt) == .tt
#guard simplify (.imp .tt neg) == neg
#guard simplify (.imp neg .ff) == .not neg
-- `¬ True` is `False`, and the rules apply after the parts are simplified
#guard simplify (.not (.and .tt .tt)) == .ff
-- a numbered integer whose formula becomes `True` disappears
#guard simplify (.forall_ .int (.eq (.tmp 0) (.var x)) (.imp neg (.and .tt .tt))) == .tt
-- one whose formula stays keeps its fact
#guard simplify (.forall_ .int (.eq (.tmp 0) (.var x)) (.and .tt (.lt (.tmp 0) (.lit 1)))) ==
  .forall_ .int (.eq (.tmp 0) (.var x)) (.lt (.tmp 0) (.lit 1))

-- the same for a numbered value
#guard simplify (.forall_ .val (.isList (.tmp 0)) (.and .tt .tt)) == .tt
#guard simplify (.forall_ .val .ff (.isList (.tmp 0))) == .tt
#guard simplify (.forall_ .val (.isList (.tmp 0)) (.and .tt (.eq (.len (.tmp 0)) (.lit 0)))) ==
  .forall_ .val (.isList (.tmp 0)) (.eq (.len (.tmp 0)) (.lit 0))

-- the atoms on stores stay as they are
#guard simplify (.and .tt (.ok .init (.deref (.var x)))) == .ok .init (.deref (.var x))
#guard simplify (.forall_ .val (.gives .init (.len (.var x)) (.tmp 0)) (.and .tt .ff)) ==
  .forall_ .val (.gives .init (.len (.var x)) (.tmp 0)) .ff
#guard simplify (.and (.isCtor (.var x)) (.vok (.payload x (.var x)))) ==
  .and (.isCtor (.var x)) (.vok (.payload x (.var x)))

end SimplifyTest
