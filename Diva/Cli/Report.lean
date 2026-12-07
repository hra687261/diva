import Diva.AbsInt.Infer
import Diva.Frontend.Loc
import Diva.Frontend.Overflow
import Diva.Cli.Inline
import Diva.Frontend.Desugar

/-!
# Diagnostics (untrusted)

Says where a program may fail, and why. `diagnose` follows `mayFailExt`, the analysis
with arrays, refs and exceptions: the same abstract environments, and only the branches
that can be taken. At each place where one of its local checks fails, it gives a
message with the code. `uncaught` gives the top-level items that may raise an exception
that isn't caught. `mayFailExt` is `mayFail` with the store and exceptions analysed.
Without arrays, refs, `raise` and `try`, the two are the same.

Nothing here is proved. The verified answer is `mayFail` (see `safe`). `mayFailExt`
isn't proved yet.

This is separate from `mayFail` so that the checker stays small: `mayFail` is proved
and run by the kernel (`decide`), and messages would add strings and printing to
both. If `mayFailExt` says the program may fail but `diagnose` finds nothing, `report`
still says "may fail".

TODO: in the future, find a way to merge the two in a clean way
-/

namespace Diva.Report

open AbsInt AbsDomain NumDomain

variable {A : Type} [NumDomain A] [ToString A]

/-- What a message of `diagnose` is about. -/
inductive MsgKind where
  /-- A call that may break the `requires` of the function called, at the call. -/
  | requires
  /-- Another place where the program may fail. -/
  | other
  deriving BEq

/-- A message of `diagnose`: what it is about, the span of the code that it is about, and
    its text, with the position. -/
structure Msg where
  kind : MsgKind
  span : Span
  text : String
  deriving BEq

/-- The code that a message is about, in backquotes, cut to 60 characters. It is the
    text of the file at the span of `l`, as the user wrote it (`code` gives it). If the
    file has no text there, for example for a check that DIVA added, it is the
    expression `e`, printed. -/
def snippet (code : Span → String) (e : Expr) (l : Loc) : String :=
  let s := match code l.span with
    | "" => ppExpr e
    | s => s
  if s.length ≤ 60 then s!"`{s}`" else s!"`{s.take 57}...`"

/-- Why a call of `af` on `aa` may fail (when `callMayFail` says so). -/
def callReason (af aa : AVal A) : String :=
  match af.sum with
  | none =>
    if af.within Flat.fnV then "calls a function the analysis knows nothing about"
    else s!"may call something that is not a function ({af})"
  | some S =>
    if !af.toFlat.leq Flat.bot || af.elems.isSome then
      s!"may call something that is not a function ({af})"
    else if !aa.flat.leq S.pre then
      s!"the argument ({aa}) is not in the precondition ({S.pre})"
    else "the function called may fail"

/-- Why `op` may fail on `a` and `b` (when `opMayFail` says so). -/
def opReason (op : BinOp) (a b : AVal A) : String :=
  match op with
  | .eq | .ne => s!"the operands may not be two integers or two booleans ({a} and {b})"
  | .div | .mod =>
    let ints := a.within Flat.ints && b.within Flat.ints
    let zero := (cmpEq b.int (const 0)).1
    ", ".intercalate
      ((if ints then [] else [s!"the operands may not be integers ({a} and {b})"]) ++
       (if zero then [s!"possible division by zero (divisor: {b})"] else []))
  | _ => s!"the operands may not be integers ({a} and {b})"

/-- `σ`, with each function of the group `fs` bound to its summary in `σ`, changed to say
    that the function doesn't fail. The bodies of a group are analysed so, as in
    `mayFail`. -/
def noFails (fs : Group) (σ : AEnv A) : AEnv A :=
  fs.map (fun m =>
    let a := σ.get m.1
    (m.1, match a.sum with
      | some S => AVal.summary { S with fails := false }
      | none => a)) ++ σ

mutual

/-- The messages for `e`, analysed in `σ` with the hints `H`. `l` has the positions of
    `e`, `place` prints a span (`""` for none), and `code` gives the source text of a
    span (`""` for none). If `e` is in a copy of a function at a call (`Inline.copy`),
    `call` is the span of the innermost such call. A `requires` check that may fail is
    reported at that call. `joins` are the join points of C (`Program.joins`): their calls
    aren't in the file, so the failures of a call of one are reported inside it. -/
def diagnose (H : Hints A) (joins : List Var) (place code : Span → String) (call : Option Span) :
    AEnv A → Expr → Loc → List Msg
  | _, .int _, _ | _, .bool _, _ | _, .unit, _ | _, .nil, _ => []
  | σ, .var x, l => if (σ.lookup x).isNone then [msg l s!"`{x}` may be unbound"] else []
  | σ, e@(.binop op a b), l =>
    let va := aevalExt H σ a
    let vb := aevalExt H σ b
    diagnose H joins place code call σ a (l.kid 0) ++ diagnose H joins place code call σ b (l.kid 1) ++
      (if opMayFail op va vb then [msg l s!"{snippet code e l}: {opReason op va vb}"] else [])
  | σ, e@(.cons a b), l =>
    let vb := aevalExt H σ b
    diagnose H joins place code call σ a (l.kid 0) ++ diagnose H joins place code call σ b (l.kid 1) ++
      (if vb.within Flat.listV then []
       else [msg l s!"{snippet code e l}: the tail may not be a list ({vb})"])
  -- a `requires` check (`BindingOf.withRequires`): reported at the call that breaks it
  | σ, .letin x e1@(.assert c) e2, l =>
    let v1 := aevalExt H σ e1
    if x == Var.requires then
      let vc := aevalExt H σ c
      let values := ", ".intercalate
        ((freeNames [] c).eraseDups.map fun y => s!"{y}: {aevalExt H σ (.var y)}")
      -- the clause as the contract writes it, and where it is, if the file has it
      let clause := (l.kid 0).span
      let req := match code clause with
        | "" => s!"the requires `{condText c}`"
        | s => match place clause with
          | "" => s!"`{s}`"
          | p => s!"`{s}` at {p}"
      let broken :=
        if !vc.within Flat.anyBool then [msg l s!"{req} may not be a boolean ({vc})"]
        else if vc.ff then
          [match call with
           | some sp =>
             let what := match code sp with
               | "" => "the call"
               | s => s!"`{s}`"
             atSpan sp s!"{what}: may break {req} ({values})" .requires
           -- The check isn't in a copy of the function at a call. It is in the body of a
           -- recursive function, analysed once with the values of all its calls, which
           -- the summary joins (`n` in [-1, 10] for `sum(10)` and `sum(n - 1)`). No call
           -- is known to break the `requires`. So the message has the kind `.other`, and
           -- `prove` doesn't print it.
           | none => msg l s!"a call may break {req} ({values})"]
        else []
      -- after an `assert` whose condition can't hold, `afterAssert` is `none`: the code
      -- after it never runs, and gets no messages
      diagnose H joins place code call σ c (l.kid 0 |>.kid 0) ++ broken ++
        ((σ.afterAssert e1).map fun σ' =>
          diagnose H joins place code call ((x, v1) :: σ') e2 (l.kid 1)).getD []
    -- the check of `a % b` in C (`Var.rem`): its message says which case fails
    else if x == Var.rem && (aevalExt H σ c).ff then
      diagnose H joins place code call σ c (l.kid 0 |>.kid 0) ++
        [msg l s!"{snippet code e2 l}: may be `INT_MIN % -1`, whose quotient doesn't fit in \
          an `int` (undefined in C)"] ++
        ((σ.afterAssert e1).map fun σ' =>
          diagnose H joins place code call ((x, v1) :: σ') e2 (l.kid 1)).getD []
    else
      diagnose H joins place code call σ e1 (l.kid 0) ++
        ((σ.afterAssert e1).map fun σ' =>
          diagnose H joins place code call ((x, v1) :: σ') e2 (l.kid 1)).getD []
  | σ, e@(.letin x e1 e2), l =>
    let v1 := aevalExt H σ e1
    -- a copy of a function at a call (`Inline.copy`): its messages name the call
    -- (a message at the call itself already shows it, so it gets no suffix)
    if x == Var.call then
      let suffix := match code l.span with
        | "" => ""
        | s => s!" (in the call `{s}`)"
      (((σ.afterAssert e1).map fun σ' =>
        diagnose H joins place code (some l.span) ((x, v1) :: σ') e2 (l.kid 1)).getD []).map fun m =>
        if m.span == l.span then m else { m with text := m.text ++ suffix }
    else
    match Overflow.intType? e with
    -- a check that `Overflow.check` adds: its message is about the operation `e1`
    | some t =>
      diagnose H joins place code call σ e1 (l.kid 0) ++
        (if ((σ.afterAssert e1).map fun σ' => mayFailExt H ((x, v1) :: σ') e2).getD false then
           [msg l s!"{snippet code e1 (l.kid 0)}: may overflow {t.describe} (result: {v1})"]
         else [])
    | none =>
      diagnose H joins place code call σ e1 (l.kid 0) ++
        ((σ.afterAssert e1).map fun σ' =>
          diagnose H joins place code call ((x, v1) :: σ') e2 (l.kid 1)).getD []
  -- a body that no call reaches (its parameter has no value) can't fail
  | σ, .lam x b, l =>
    if (H.param x).leq Flat.bot then []
    else diagnose H joins place code none ((x, AVal.ofFlat (H.param x)) :: σ) b (l.kid 0)
  | σ, e@(.app f a), l =>
    let vf := aevalExt H σ f
    let va := aevalExt H σ a
    -- a call of a join point of C isn't in the file: its failures are reported inside it
    let join := match f with
      | .var g => joins.contains g
      | _ => false
    diagnose H joins place code call σ f (l.kid 0) ++ diagnose H joins place code call σ a (l.kid 1) ++
      (if callMayFail vf va && !join then [msg l s!"{snippet code e l}: {callReason vf va}"]
       else [])
  | σ, .letand f x b r, l =>
    let fs := (ExprOf.letand f x b r).group.1
    let σg := letandEnv false true H σ f x b r
    -- the bodies, assuming that the functions of the group don't fail (as in `mayFail`)
    let σb := noFails fs σg
    let rejected :=
      if (σg.get f).sum.isNone then
        [msg l s!"{", ".intercalate (fs.map (s!"`{·.1}`"))}: the result of a body is not in \
          its claimed result, so the calls of these functions are unknown"]
      else []
    (if (H.param x).leq Flat.bot then []
     else diagnose H joins place code none ((x, AVal.ofFlat (H.param x)) :: σb) b (l.kid 0)) ++
      rejected ++ diagnoseChain H joins place code call σb σg r (l.kid 1)
  | σ, .letrec f x b e2, l =>
    -- the body, assuming that the recursive calls don't fail (as in `mayFail`)
    let P := H.param x
    let vf := aevalExt H σ (.letrec f x b (.var f))
    let S : Summary A :=
      ⟨P, restPres H b, H.result f, false, (vf.sum.map Summary.raises).getD Flat.ctorV⟩
    let rejected :=
      if vf.sum.isNone then
        [msg l s!"`{f}`: the result of its body is not in the claimed result \
          ({H.result f}), so its calls are unknown"]
      else []
    (if P.leq Flat.bot then []
     else diagnose H joins place code none ((x, AVal.ofFlat P) :: (f, AVal.summary S) :: σ) b (l.kid 0)) ++
      rejected ++
      diagnose H joins place code call ((f, vf) :: σ) e2 (l.kid 1)
  | σ, .ite c t e, l =>
    let vc := aevalExt H σ c
    diagnose H joins place code call σ c (l.kid 0) ++
      (if vc.within Flat.anyBool then []
       else [msg (l.kid 0) s!"{snippet code c (l.kid 0)} may not be a boolean ({vc})"]) ++
      (if vc.tt then
        ((σ.assume c true).map (diagnose H joins place code call · t (l.kid 1))).getD []
       else []) ++
      (if vc.ff then
        ((σ.assume c false).map (diagnose H joins place code call · e (l.kid 2))).getD []
       else [])
  | σ, e@(.assert c), l =>
    let vc := aevalExt H σ c
    diagnose H joins place code call σ c (l.kid 0) ++
      (if !vc.within Flat.anyBool then
         [msg l s!"{snippet code e l}: the condition may not be a boolean ({vc})"]
       else if vc.ff then [msg l s!"{snippet code e l} may fail"]
       else [])
  | σ, e@(.matchList s n x xs c), l =>
    let vs := aevalExt H σ s
    diagnose H joins place code call σ s (l.kid 0) ++
      (if vs.within Flat.listV then [] else [msg l s!"{snippet code e l}: may not match a list ({vs})"]) ++
      (if vs.mayBeNilI then diagnose H joins place code call σ n (l.kid 1) else []) ++
      (if vs.headsI.leq Flat.bot then []
       else diagnose H joins place code call ((xs, vs.tailsI) :: (x, AVal.ofFlat vs.headsI) :: σ) c (l.kid 2))
  -- the store (as in `mayFailExt`)
  | σ, e@(.ref site v), l =>
    diagnose H joins place code call σ v (l.kid 0) ++ writeMsgs l e [site] (aevalExt H σ v)
  | σ, e@(.deref r), l =>
    let ar := aevalExt H σ r
    diagnose H joins place code call σ r (l.kid 0) ++
      (if ar.refsOnly then [] else [msg l s!"{snippet code e l}: may not be a ref ({ar})"])
  | σ, e@(.assign r v), l =>
    let ar := aevalExt H σ r
    diagnose H joins place code call σ r (l.kid 0) ++ diagnose H joins place code call σ v (l.kid 1) ++
      (if ar.refsOnly then writeMsgs l e ar.refs (aevalExt H σ v)
       else [msg l s!"{snippet code e l}: may not be a ref ({ar})"])
  | σ, e@(.alloc site n v), l =>
    let an := aevalExt H σ n
    diagnose H joins place code call σ n (l.kid 0) ++ diagnose H joins place code call σ v (l.kid 1) ++
      (if !an.within Flat.ints then
         [msg l s!"{snippet code e l}: the length may not be an integer ({an})"]
       else if (cmpLe (const 0) an.int).2 then
         [msg l s!"{snippet code e l}: the length may be negative ({an})"]
       else if !an.flat.leq (H.len site) then
         [msg l s!"{snippet code e l}: the length ({an}) is not in the hint `!{site}.length` \
           ({H.len site})"]
       else []) ++
      writeMsgs l e [site] (aevalExt H σ v)
  | σ, e@(.get a i), l =>
    diagnose H joins place code call σ a (l.kid 0) ++ diagnose H joins place code call σ i (l.kid 1) ++
      accessMsgs l e (aevalExt H σ a) (aevalExt H σ i)
  | σ, e@(.set a i v), l =>
    let aa := aevalExt H σ a
    diagnose H joins place code call σ a (l.kid 0) ++ diagnose H joins place code call σ i (l.kid 1) ++
      diagnose H joins place code call σ v (l.kid 2) ++
      (match accessMsgs l e aa (aevalExt H σ i) with
       | [] => writeMsgs l e aa.arrs (aevalExt H σ v)
       | ms => ms)
  | σ, e@(.len a), l =>
    let aa := aevalExt H σ a
    diagnose H joins place code call σ a (l.kid 0) ++
      (if aa.arrsOnly then [] else [msg l s!"{snippet code e l}: may not be an array ({aa})"])
  | σ, e@(.listLen a), l =>
    let va := aevalExt H σ a
    diagnose H joins place code call σ a (l.kid 0) ++
      (if va.within Flat.listV then [] else [msg l s!"{snippet code e l}: may not be a list ({va})"])
  -- exceptions (as in `mayFailExt`)
  | σ, .ctor _ a, l => diagnose H joins place code call σ a (l.kid 0)
  | σ, e@(.raise v), l =>
    let vv := aevalExt H σ v
    diagnose H joins place code call σ v (l.kid 0) ++
      (if vv.ctorsOnly then [] else [msg l s!"{snippet code e l}: may not raise an exception ({vv})"])
  | σ, .tryw a k h, l =>
    let ea := raisesExt H σ a
    diagnose H joins place code call σ a (l.kid 0) ++
      (if ea.leq Flat.bot then [] else diagnose H joins place code call ((k, AVal.ofFlat ea) :: σ) h (l.kid 1))
  | σ, e@(.ctorCase s c x h m), l =>
    let vs := aevalExt H σ s
    diagnose H joins place code call σ s (l.kid 0) ++
      (if vs.ctorsOnly then []
       else [msg l s!"{snippet code e l}: may not match an exception or a constructor ({vs})"]) ++
      (if vs.mayBeCtor c then diagnose H joins place code call (hitEnv σ s vs c x) h (l.kid 1) else []) ++
      (if vs.mayBeOtherCtor c then diagnose H joins place code call (σ.bind s (vs.withoutCtor c)) m (l.kid 2)
       else [])
where
  /-- `m`, after the position of `l` if `place` prints one. -/
  msg (l : Loc) (m : String) (kind : MsgKind := .other) : Msg := atSpan l.span m kind
  /-- `m`, after the position `sp` if `place` prints one. -/
  atSpan (sp : Span) (m : String) (kind : MsgKind := .other) : Msg :=
    let p := place sp
    ⟨kind, sp, if p.isEmpty then m else s!"{p}: {m}"⟩
  /-- The messages of the write `e` of `v` to the sites `ss`: for each site whose
      hint `!s` doesn't contain `v`. -/
  writeMsgs (l : Loc) (e : Expr) (ss : List Nat) (v : AVal A) : List Msg :=
    ss.filterMap fun s =>
      if v.flat.leq (H.cell s) then none
      else some (msg l s!"{snippet code e l}: the value written ({v}) is not in the hint \
        `!{s}` ({H.cell s})")
  /-- The messages of the access `e` to the array `a` at the index `i`. -/
  accessMsgs (l : Loc) (e : Expr) (a i : AVal A) : List Msg :=
    if !a.arrsOnly then [msg l s!"{snippet code e l}: may not be an array ({a})"]
    else if inBounds H a i then []
    else [msg l s!"{snippet code e l}: the index ({i}) may be out of bounds (length: \
      {Hints.joinAt H.len a.arrs})"]

/-- The messages of the other functions of a group, whose chain goes on with `e`
    (`ExprOf.group`), then those of the code after the group. The bodies are analysed in
    `σb`, and the code after the group in `σ`. -/
def diagnoseChain (H : Hints A) (joins : List Var) (place code : Span → String)
    (call : Option Span) (σb σ : AEnv A) : Expr → Loc → List Msg
  | .letand _ y c r, l =>
    (if (H.param y).leq Flat.bot then []
     else diagnose H joins place code none ((y, AVal.ofFlat (H.param y)) :: σb) c (l.kid 0)) ++
      diagnoseChain H joins place code call σb σ r (l.kid 1)
  | .letrec _ y c e2, l =>
    (if (H.param y).leq Flat.bot then []
     else diagnose H joins place code none ((y, AVal.ofFlat (H.param y)) :: σb) c (l.kid 0)) ++
      diagnose H joins place code call σ e2 (l.kid 1)
  | _, _ => []

end

/-- The message for the top-level item `e`, if it may raise an exception that isn't
    caught. -/
def uncaughtItem (H : Hints A) (place code : Span → String) (σ : AEnv A) (e : Expr) (l : Loc) :
    List Msg :=
  let r := raisesExt H σ e
  if r.leq Flat.bot then []
  else
    let p := place l.span
    let m := s!"{snippet code e l}: may raise an exception that isn't caught ({r})"
    [⟨.other, l.span, if p.isEmpty then m else s!"{p}: {m}"⟩]

mutual

/-- The messages for the exceptions that the program `e` may raise without catching
    them: one for each top-level item of `e` that may raise one. `e`'s top-level items
    are its `let`s and `let rec`s, one inside the other, and the expression at the end. -/
def uncaught (H : Hints A) (place code : Span → String) :
    AEnv A → Expr → Loc → List Msg
  | σ, .letin x e1 e2, l =>
    uncaughtItem H place code σ e1 (l.kid 0) ++
      uncaught H place code ((x, aevalExt H σ e1) :: σ) e2 (l.kid 1)
  | σ, .letrec f x b e2, l =>
    uncaught H place code ((f, aevalExt H σ (.letrec f x b (.var f))) :: σ) e2 (l.kid 1)
  | σ, .letand f x b r, l =>
    uncaughtAfter H place code (letandEnv false true H σ f x b r) r (l.kid 1)
  | σ, e, l => uncaughtItem H place code σ e l

/-- `uncaught` on the code after a group, whose chain goes on with `e`
    (`ExprOf.group`). `σ` has the functions of the group. -/
def uncaughtAfter (H : Hints A) (place code : Span → String) (σ : AEnv A) :
    Expr → Loc → List Msg
  | .letand _ _ _ r, l => uncaughtAfter H place code σ r (l.kid 1)
  | .letrec _ _ _ e2, l => uncaught H place code σ e2 (l.kid 1)
  | _, _ => []

end

/-- What the analysis uses that isn't proved yet: the inlining of function calls and the
    calls on literals that are run (`Inline.expand`), and the analysis of the store, of
    exceptions and of the elements of lists. -/
def unprovedParts : String :=
  "the inlining of function calls, the calls on literals that are run, and the analysis \
    of arrays, refs, exceptions and the elements of lists, aren't proved yet"

/-- What `diva check` says when the program can't fail, but only the parts of the
    analysis that aren't proved yet (`unprovedParts`) show it. -/
def unprovedSafe : String := s!"no runtime error found, but not proved: {unprovedParts}"

/-- `e` with its calls replaced by copies of the functions called (`Inline.expand`), and
    the hints of the analysis that isn't proved yet for it. `l` has the positions of
    `e`. `inference` holds the settings of `inferHints`. With a fuel, the calls on literals are run, and
    replaced by their results (see `Inline.expand`). `joins` are the join points of C
    (`Program.joins`): they aren't copied. -/
def unprovedHints (σ : AEnv A) (e : Expr) (fixed : Hints A := []) (l : Loc := default)
    (inference : InferOptions := {}) (fuel : Option Nat := none) (joins : List Var := []) : LExpr × Hints A :=
  let e' := Inline.expand joins [] fuel [] e l
  (e', inferHints σ e'.expr fixed (ext := true) (inference := inference))

/-- Whether `e` may fail, or raise an exception that it doesn't catch, by the analysis that
    isn't proved yet (`mayFailExt`), with its calls replaced by copies (see `unprovedHints`). -/
def mayFailUnproved (σ : AEnv A) (e : Expr) (fixed : Hints A := []) (inference : InferOptions := {})
    (fuel : Option Nat := none) (joins : List Var := []) : Bool :=
  let (e', HS) := unprovedHints σ e fixed (inference := inference) (fuel := fuel) (joins := joins)
  mayFailExt HS σ e'.expr

/-- The lines of the messages `ms`: each text once, then the lines that `excerpt` gives
    for its span (the source line, with `^` under the code). A copy of a function gives
    its messages again: they are kept once. -/
def lines (excerpt : Span → List String) (ms : List Msg) : List String :=
  let once := ms.foldl (init := []) fun acc m =>
    if acc.any (·.text == m.text) then acc else acc ++ [m]
  once.flatMap fun m => m.text :: excerpt m.span

/-- What `diva check` prints for the program `e`: where `e` may fail, or that it
    can't fail. `σ` gives the values of the variables that `e` uses without
    defining them (`[]` for a complete program). `inferHints` infers the hints, but
    uses the hints of `fixed` unchanged. The report still checks the hints of
    `fixed`. `l` has the positions of `e`, `place` prints a span (`""` for none), and
    `code` gives the source text of a span (`""` for none). `excerpt` gives the lines
    printed under each message (none by default). `inference` holds the settings of `inferHints`,
    and `fuel` and `joins` those of `unprovedHints`.

    If the checker (`mayFail`) proves that `e` can't fail, the report says so.
    Otherwise it follows the analysis with arrays, refs and exceptions (`mayFailExt`), which
    isn't proved yet: the places where it says `e` may fail or raise an exception that
    isn't caught, or `unprovedSafe`. -/
def report (σ : AEnv A) (e : Expr) (fixed : Hints A := []) (l : Loc := default)
    (place : Span → String := fun _ => "") (code : Span → String := fun _ => "")
    (inference : InferOptions := {}) (fuel : Option Nat := none) (joins : List Var := [])
    (excerpt : Span → List String := fun _ => []) : List String :=
  -- the hints that the checker can confirm, then those of the analysis that isn't proved
  let H := inferHints σ e fixed (inference := inference)
  let (⟨e', l'⟩, HS) := unprovedHints σ e fixed l inference fuel joins
  if !mayFail H σ e then ["no runtime error is possible"]
  else if mayFailExt HS σ e' then
    let ds := diagnose HS joins place code none σ e' l' ++ uncaught HS place code σ e' l'
    match lines excerpt ds with
    | [] => ["may fail"]   -- not expected: `diagnose` follows `mayFailExt`
    | ds => ds
  else [unprovedSafe]

/-- The messages about the calls of `e` that may break a `requires`, as `report` gives
    them, but without the other messages. The arguments are those of `report`.
    `diva prove` prints them when Lean rejects its proofs: such a call makes the proof
    of the top-level expressions fail. -/
def brokenRequires (σ : AEnv A) (e : Expr) (l : Loc := default)
    (place : Span → String := fun _ => "") (code : Span → String := fun _ => "")
    (inference : InferOptions := {}) (fuel : Option Nat := none) (joins : List Var := [])
    (excerpt : Span → List String := fun _ => []) : List String :=
  let (⟨e', l'⟩, HS) := unprovedHints σ e [] l inference fuel joins
  let ds := (diagnose HS joins place code none σ e' l').filter (·.kind == .requires)
  lines excerpt ds

end Diva.Report
