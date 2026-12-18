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
#guard simplify (.allTmp (.eq (.tmp 0) (.var x)) (.imp neg (.and .tt .tt))) == .tt
-- one whose formula stays keeps its fact
#guard simplify (.allTmp (.eq (.tmp 0) (.var x)) (.and .tt (.lt (.tmp 0) (.lit 1)))) ==
  .allTmp (.eq (.tmp 0) (.var x)) (.lt (.tmp 0) (.lit 1))

end SimplifyTest
