import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail
import Diva.Verify.Opt

/-!
# Certificates (trusted)

A certificate is a Lean file that states, as a theorem, that a program never fails.
It contains the program and the hints of the analysis, as Lean terms. The
proof is `safe`: the kernel runs `mayFail` on the program with these hints
(`decide +kernel`), and `safe` turns its answer into the theorem.

Trusted: the printing of the program into Lean. The theorem is about the printed program,
so a wrong printing gives a theorem about another program.

Not trusted: the hints and the inference (`inferHints`). The kernel checks the hints
again.
-/

namespace Diva.Cert

open AbsInt

/-- `s` as a Lean string literal. -/
def str (s : String) : String := s.quote

/-- `v` as a Lean term of type `Var`: `⟨3, "x"⟩`. -/
def var (v : Var) : String := s!"⟨{v.id}, {str v.name}⟩"

/-- `n` as a Lean term of type `Int`, in parentheses if it is negative. -/
def int (n : Int) : String := if n < 0 then s!"({n})" else toString n

def binOp : BinOp → String
  | .add => ".add" | .sub => ".sub" | .mul => ".mul" | .div => ".div" | .mod => ".mod"
  | .eq => ".eq" | .ne => ".ne" | .lt => ".lt" | .le => ".le" | .gt => ".gt" | .ge => ".ge"
  | .band => ".band" | .bor => ".bor" | .bxor => ".bxor" | .shl => ".shl" | .shr => ".shr"

/-- `e` as a Lean term of type `Diva.Expr`. -/
def expr : Expr → String
  | .int n => s!"(.int {int n})"
  | .bool b => s!"(.bool {b})"
  | .unit => ".unit"
  | .var x => s!"(.var {var x})"
  | .app f a => s!"(.app {expr f} {expr a})"
  | .lam x b => s!"(.lam {var x} {expr b})"
  | .letin x a b => s!"(.letin {var x} {expr a} {expr b})"
  | .letrec f x a b => s!"(.letrec {var f} {var x} {expr a} {expr b})"
  | .letand f x a b => s!"(.letand {var f} {var x} {expr a} {expr b})"
  | .ite c t e => s!"(.ite {expr c} {expr t} {expr e})"
  | .binop op a b => s!"(.binop {binOp op} {expr a} {expr b})"
  | .nil => ".nil"
  | .cons a b => s!"(.cons {expr a} {expr b})"
  | .matchList s n x xs c => s!"(.matchList {expr s} {expr n} {var x} {var xs} {expr c})"
  | .assert c => s!"(.assert {expr c})"
  | .alloc site n v => s!"(.alloc {site} {expr n} {expr v})"
  | .get a i => s!"(.get {expr a} {expr i})"
  | .set a i v => s!"(.set {expr a} {expr i} {expr v})"
  | .len a => s!"(.len {expr a})"
  | .listLen a => s!"(.listLen {expr a})"
  | .ref site v => s!"(.ref {site} {expr v})"
  | .deref r => s!"(.deref {expr r})"
  | .assign r v => s!"(.assign {expr r} {expr v})"
  | .ctor t v => s!"(.ctor {var t} {expr v})"
  | .raise v => s!"(.raise {expr v})"
  | .tryw a k h => s!"(.tryw {expr a} {var k} {expr h})"
  | .ctorCase s t x h m => s!"(.ctorCase {expr s} {var t} {var x} {expr h} {expr m})"
  | .field e i => s!"(.field {expr e} {i})"
  | .setField e i v => s!"(.setField {expr e} {i} {expr v})"
  | .record fs => s!"(.record [{", ".intercalate (fields fs)}])"
where
  /-- The fields `fs` of a record, as Lean terms. -/
  fields : List Expr → List String
    | [] => []
    | f :: fs => expr f :: fields fs

def bound : Bound → String
  | .negInf => ".negInf"
  | .fin n => s!"(.fin {int n})"
  | .posInf => ".posInf"

def itv : Itv → String
  | .bot => ".bot"
  | .range lo hi => s!"(.range {bound lo} {bound hi})"

/-- `u` as a Lean term of type `ItvUnion`. Without gaps, the term is `.ofItv` of its hull. -/
def iunion (u : ItvUnion) : String :=
  match u.gaps with
  | [] => s!"(.ofItv {itv u.hull})"
  | gs =>
    let gaps := ", ".intercalate (gs.map fun (a, b) => s!"({int a}, {int b})")
    s!"⟨{itv u.hull}, [{gaps}]⟩"

/-- `a` as a Lean term of type `Flat ItvUnion`. The sites (`refs`, `arrs`) are printed only
    if there are some, `record` only if it is `true`, and `fields` only if they are known. -/
partial def flat (a : Flat ItvUnion) : String :=
  let fields := match a.fields with
    | some ws => s!", fields := some [{", ".intercalate (ws.map flat)}]"
    | none => ""
  let more := (if a.refs.isEmpty then "" else s!", refs := {a.refs}") ++
    (if a.arrs.isEmpty then "" else s!", arrs := {a.arrs}") ++
    (if a.record then ", record := true" else "") ++ fields
  s!"\{ int := {iunion a.int}, tt := {a.tt}, ff := {a.ff}, unit := {a.unit}, " ++
  s!"list := {a.list}, fn := {a.fn}, loc := {a.loc}, ctor := {a.ctor}{more}, " ++
  s!"len := {iunion a.len} }"

/-- `k` as a Lean term of type `HintKey`. -/
def hintKey : HintKey → String
  | .param x => s!".param {var x}"
  | .result f => s!".result {var f}"
  | .cell s => s!".cell {s}"
  | .len s => s!".len {s}"

/-- `H` as a Lean term of type `Hints ItvUnion`, one hint per line. -/
def hints (H : Hints ItvUnion) : String :=
  match H with
  | [] => "[]"
  | _ => "[\n" ++ ",\n".intercalate (H.map fun (k, a) => s!"  ({hintKey k}, {flat a})") ++ "]"

/-- The certificate of `e`, with the hints `H`: a Lean file stating that `e` never
    fails. `none` if `mayFail` says `e` may fail with `H`. It uses the facts (`rels`) only if
    the check without them fails, as it costs more. -/
def certificate (H : Hints ItvUnion) (e : Expr) : Option String :=
  let rels := mayFail H [] e false
  if rels && mayFail H [] e then none
  else some s!"import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  {expr e}

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := {hints H}

/-- The program never fails, whatever the starting store. -/
theorem program_safe \{μ μ' : Diva.Store} \{k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := {rels}) (by decide +kernel)
"

/-- The certificate of the optimisation of `e`, with the hints `H`: a Lean file stating
    that `e` and its optimised version are equivalent. The kernel runs `opt` with `H` to
    check that the printed program is that version. It doesn't run the inference that
    gave `H`. If `mayFail` says that `e` never fails, `opt` also erases the checks
    (`E`), and the kernel runs `mayFail` too. -/
def optCertificate (H : Hints ItvUnion) (e : Expr) : String :=
  let E := !mayFail H [] e
  let correct := if E then
      "/-- The analysis proves that `source` never fails: the kernel runs `mayFail`. -/
theorem source_safe : Diva.AbsInt.mayFail hints ([] : Diva.AbsInt.AEnv Diva.AbsInt.ItvUnion) source = false := by
  decide +kernel

/-- `optimized` is equivalent to `source`: if one of them gives an outcome, the other
    gives a related outcome, with related stores. Related values are equal, except
    closures, whose bodies may be optimised. The checks are erased: `source` never fails. -/
theorem optimized_correct : Diva.Opt.Equiv hints true source optimized :=
  opt_source ▸ Diva.Opt.opt_erase_correct_of_mayFail hints source source_safe"
    else
      "/-- `optimized` is equivalent to `source`: if one of them gives an outcome, the other
    gives a related outcome, with related stores. Related values are equal, except
    closures, whose bodies may be optimised. -/
theorem optimized_correct : Diva.Opt.Equiv hints false source optimized :=
  opt_source ▸ Diva.Opt.opt_correct hints source"
  s!"import Diva.AbsInt.ItvUnion
import Diva.Verify.OptSound

/-! Certificate written by `diva opt --cert`. The theorem `optimized_correct` states
that `optimized` is equivalent to `source`. -/

/-- The program. -/
def source : Diva.Expr :=
  {expr e}

/-- The hints of the analysis. `opt` uses them to choose what to rewrite. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := {hints H}

/-- The optimised program. -/
def optimized : Diva.Expr :=
  {expr (Opt.opt H E ([] : AEnv ItvUnion) e)}

/-- `opt`, run by the kernel with the hints, gives `optimized`. -/
theorem opt_source : Diva.Opt.opt hints {E} ([] : Diva.AbsInt.AEnv Diva.AbsInt.ItvUnion) source = optimized := by
  decide +kernel

{correct}
"

end Diva.Cert
