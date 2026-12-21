import Diva.AbsInt.Aeval
import Diva.Frontend.Desugar

/-!
# Reasons (untrusted)

Why a check of `diagnose` may fail (`Reason`), and the text of each reason.
-/

namespace Diva.Report

open AbsInt AbsDomain NumDomain

variable {A : Type} [NumDomain A] [ToString A]

/-- Why a check may fail. `V`: the values it shows, `F`: the descriptions of values
    (hints, preconditions). -/
inductive Reason (V F : Type) where
  | unbound (x : Var)
  | notIntsOrBools (a b : V)
  | notInts (a b : V)
  | divZero (divisor : V)
  | negShift (amount : V)
  | tailNotList (tail : V)
  /-- The `requires` `cond`, written at `clause`, may not be a boolean. -/
  | requiresNotBool (clause : Span) (cond : Expr) (v : V)
  /-- The call `call` (or a call, if `none`) may break the `requires` `cond`. -/
  | requiresBroken (call : Option Span) (clause : Span) (cond : Expr) (vals : List (Var × V))
  | remOverflow
  | uninit
  | noReturn
  | overflow (t : IntType) (result : V)
  | entryElems
  | entryRels
  | callFails
  | callUnknown
  | notFn (f : V)
  | argNotPre (arg : V) (pre : F)
  | argNoPre (arg : V) (pres : List F)
  | groupRejected (fs : List Var)
  | letrecRejected (f : Var) (result : F)
  | notBool (v : V)
  | condNotBool (v : V)
  | assertFails
  | notMatchList (v : V)
  | notRef (v : V)
  | lenNotInt (v : V)
  | lenNegative (v : V)
  | lenNotInHint (site : Nat) (len : V) (hint : F)
  | writeNotInHint (site : Nat) (v : V) (hint : F)
  | notArray (v : V)
  | outOfBounds (index : V) (len : F)
  | notList (v : V)
  | notExn (v : V)
  | notCtor (v : V)
  | notRecord (field : Nat) (v : V)
  | uncaught (raises : F)
  deriving BEq

/-- The text of `r`. `place` and `code` print a span and its text. -/
def Reason.text (place code : Span → String) : Reason (AVal A) (Flat A) → String
  | .unbound x => s!"`{x}` may be unbound"
  | .notIntsOrBools a b => s!"the operands may not be two integers or two booleans ({a} and {b})"
  | .notInts a b => s!"the operands may not be integers ({a} and {b})"
  | .divZero b => s!"possible division by zero (divisor: {b})"
  | .negShift b => s!"possible shift by a negative amount ({b})"
  | .tailNotList v => s!"the tail may not be a list ({v})"
  | .requiresNotBool sp c v => s!"{req sp c} may not be a boolean ({v})"
  | .requiresBroken call sp c vs =>
    let values := ", ".intercalate (vs.map fun (y, v) => s!"{y}: {v}")
    match call with
    | some cs =>
      let what := match code cs with
        | "" => "the call"
        | s => s!"`{s}`"
      s!"{what}: may break {req sp c} ({values})"
    | none => s!"a call may break {req sp c} ({values})"
  | .remOverflow => "may be `INT_MIN % -1`, whose quotient doesn't fit in an `int` (undefined in C)"
  | .uninit => "may be read before it is set"
  | .noReturn => "the function may end here without `return`"
  | .overflow t v => s!"may overflow {t.describe} (result: {v})"
  | .entryElems => "the elements of an array may not be in the hints of the function called"
  | .entryRels =>
    "the relations between the arguments may not be those that the function called starts with"
  | .callFails => "the function called may fail"
  | .callUnknown => "calls a function the analysis knows nothing about"
  | .notFn f => s!"may call something that is not a function ({f})"
  | .argNotPre a p => s!"the argument ({a}) is not in the precondition ({p})"
  | .argNoPre a ps =>
    s!"the argument ({a}) is in none of the preconditions ({", ".intercalate (ps.map toString)})"
  | .groupRejected fs =>
    s!"{", ".intercalate (fs.map (s!"`{·}`"))}: the result of a body is not in its claimed \
      result, so the calls of these functions are unknown"
  | .letrecRejected f r =>
    s!"`{f}`: the result of its body is not in the claimed result ({r}), so its calls are unknown"
  | .notBool v => s!"may not be a boolean ({v})"
  | .condNotBool v => s!"the condition may not be a boolean ({v})"
  | .assertFails => "may fail"
  | .notMatchList v => s!"may not match a list ({v})"
  | .notRef v => s!"may not be a ref ({v})"
  | .lenNotInt v => s!"the length may not be an integer ({v})"
  | .lenNegative v => s!"the length may be negative ({v})"
  | .lenNotInHint s v h => s!"the length ({v}) is not in the hint `!{s}.length` ({h})"
  | .writeNotInHint s v h => s!"the value written ({v}) is not in the hint `!{s}` ({h})"
  | .notArray v => s!"may not be an array ({v})"
  | .outOfBounds i n => s!"the index ({i}) may be out of bounds (length: {n})"
  | .notList v => s!"may not be a list ({v})"
  | .notExn v => s!"may not raise an exception ({v})"
  | .notCtor v => s!"may not match an exception or a constructor ({v})"
  | .notRecord i v => s!"may not be a record with a field {i} ({v})"
  | .uncaught r => s!"may raise an exception that isn't caught ({r})"
where
  /-- The `requires` `c`, as the contract writes it at `sp`, and where it is, if the file
      has it. -/
  req (sp : Span) (c : Expr) : String :=
    match code sp with
    | "" => s!"the requires `{condText c}`"
    | s => match place sp with
      | "" => s!"`{s}`"
      | p => s!"`{s}` at {p}"

/-- `r` follows the code it is about without `:` (`x may fail`). -/
def Reason.verb : Reason V F → Bool
  | .uninit | .notBool _ | .assertFails => true
  | _ => false

/-- Why `op` may fail on `a` and `b` (when `opMayFail` says so). -/
def opReasons (op : BinOp) (a b : AVal A) : List (Reason (AVal A) (Flat A)) :=
  let ints := a.within Flat.ints && b.within Flat.ints
  match op with
  | .eq | .ne => [.notIntsOrBools a b]
  | .div | .mod =>
    (if ints then [] else [.notInts a b]) ++
      (if (cmpEq b.int (const 0)).1 then [.divZero b] else [])
  | .shl | .shr =>
    (if ints then [] else [.notInts a b]) ++
      (if (cmpLt b.int (const 0)).1 then [.negShift b] else [])
  | _ => [.notInts a b]

/-- Why a call of `af` on `aa` may fail (when `callMayFail` says so). -/
def callReason (af aa : AVal A) : Reason (AVal A) (Flat A) :=
  match af.sum with
  | none => if af.within Flat.fnV then .callUnknown else .notFn af
  | some S =>
    if !af.toFlat.leq Flat.bot || af.elems.isSome then .notFn af
    else if af.more.isEmpty && !aa.flat.leq S.pre then .argNotPre aa S.pre
    else if af.sums.all fun T => !aa.flat.leq T.pre then .argNoPre aa (af.sums.map (·.pre))
    else .callFails

end Diva.Report
