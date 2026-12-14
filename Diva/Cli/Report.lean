import Diva.AbsInt.Infer
import Diva.Frontend.Loc
import Diva.Frontend.Overflow
import Diva.Transform.Inline
import Diva.Frontend.Desugar

/-!
# Diagnostics (untrusted)

Says where a program may fail, and why. `diagnose` walks the program as `mayFailExt` does
(`mayFail` with arrays, refs and exceptions, unproved). At each part, it knows the same
values of the names in scope, and it skips the branches that can't be taken. Where a
local check fails, such as a division by a value that may be `0`, it gives a message.
`uncaught` gives the top-level items that may raise an uncaught exception.
`steps` gives the parts that `diagnose` visits. It is the only place that repeats the
analysis.

This is apart from `mayFail` so that the checker, run by the kernel, stays small. If
`mayFailExt` says "may fail" but `diagnose` finds nothing, `report` still says "may fail".

Trusted: `report` prints "no runtime error is possible" only when the proved checker
`mayFail` finds no possible failure.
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
  /-- The message already names its call, or is at the call. -/
  named : Bool := false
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
    else if af.more.isEmpty && !aa.flat.leq S.pre then
      s!"the argument ({aa}) is not in the precondition ({S.pre})"
    else if af.sums.all fun T => !aa.flat.leq T.pre then
      s!"the argument ({aa}) is in none of the preconditions \\
        ({", ".intercalate (af.sums.map (toString ·.pre))})"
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
    that the function doesn't fail. The bodies of a group are analyzed so, as in
    `mayFail`. -/
def noFails (fs : Group) (σ : AEnv A) : AEnv A :=
  fs.map (fun m =>
    let a := σ.get m.1
    (m.1, match a.sum with
      | some S => AVal.summary { S with fails := false }
      | none => a)) ++ σ

/-- A non-recursive `let f = fun x -> ...`, diagnosed at each call. `σ`: where it is defined. -/
structure FnDef (A : Type) where
  params : List Var
  body : Expr
  loc : Loc
  σ : AEnv A
  key : List Nat

/-- A step of `diagnose` at an expression: the messages of one of its parts, analyzed in the
    environment `σ`, or messages about the expression itself. -/
inductive Step (A : Type) where
  /-- The part `e`. `D`: the functions defined by `let` around it. -/
  | part (D : List (Var × FnDef A)) (σ : AEnv A) (e : Expr) (l : Loc) (call : Option Span)
  /-- The body `e` of a function at its call `call`, with its parameters in the context of
      the call (`σ`). `key` names this body in this context. If no message, `fallback`. -/
  | body (key : List Nat) (D : List (Var × FnDef A)) (σ : AEnv A) (e : Expr) (l : Loc)
      (call : Span) (fallback : List Msg)
  /-- Messages about the expression itself. -/
  | msgs (ms : List Msg)

/-- The body `b` of `fun x -> b`, once per precondition of `x`. A context without values
    can't fail. -/
def bodyStep (H : Hints A) (D : List (Var × FnDef A)) (σ : AEnv A) (x : Var) (b : Expr)
    (l : Loc) : List (Step A) :=
  (H.params x).filterMap fun P =>
    if P.leq Flat.bot then none else some (.part D ((x, AVal.ofFlat P) :: σ) b l none)

/-- The steps of the other functions of a group, whose chain goes on with `e`
    (`Expr.group`), then that of the code after the group. The bodies are analyzed in
    `σb`, and the code after the group in `σ`. -/
def chainSteps (H : Hints A) (D : List (Var × FnDef A)) (call : Option Span) (σb σ : AEnv A) :
    Expr → Loc → List (Step A)
  | .letand _ y c r, l => bodyStep H D σb y c (l.kid 0) ++ chainSteps H D call σb σ r (l.kid 1)
  | .letrec _ y c e2, l => bodyStep H D σb y c (l.kid 0) ++ [.part D σ e2 (l.kid 1) call]
  | _, _ => []

/-- The first summary, with its number, whose preconditions contain the arguments `vs`. -/
def usedSummary (sums : List (Summary A)) (vs : List (AVal A)) : Option (Nat × Summary A) :=
  let fits (S : Summary A) : Bool :=
    vs.length ≤ S.rest.length + 1 &&
      ((S.pre :: S.rest).zip vs).all fun (P, v) => v.flat.leq P
  ((List.range sums.length).zip sums).find? (fits ·.2)

/-- The steps of `diagnose` at `e`, in the order of the messages. The environments of the
    parts are those of `mayFailExt`, and only the branches that can be taken are kept. The
    arguments are those of `diagnose`. -/
def steps (H : Hints A) (joins : List Var) (place code : Span → String) (call : Option Span)
    (D : List (Var × FnDef A)) (key : List Nat) :
    AEnv A → Expr → Loc → List (Step A)
  | _, .int _, _ | _, .bool _, _ | _, .unit, _ | _, .nil, _ => []
  | σ, .var x, l => [.msgs (if (σ.lookup x).isNone then [msg l s!"`{x}` may be unbound"] else [])]
  | σ, e@(.binop op a b), l =>
    let va := aevalExt H σ a
    let vb := aevalExt H σ b
    [.part D σ a (l.kid 0) call, .part D σ b (l.kid 1) call,
     .msgs (if opMayFail op va vb then [msg l s!"{snippet code e l}: {opReason op va vb}"] else [])]
  | σ, e@(.cons a b), l =>
    let vb := aevalExt H σ b
    [.part D σ a (l.kid 0) call, .part D σ b (l.kid 1) call,
     .msgs (if vb.within Flat.listV then []
       else [msg l s!"{snippet code e l}: the tail may not be a list ({vb})"])]
  | σ, e@(.letin x e1 e2), l =>
    let v1 := aevalExt H σ e1
    -- the code after `e1`. After an `assert` whose condition can't hold, `afterAssert` is
    -- `none`: the code after it never runs, and gets no messages.
    let after (call : Option Span) : List (Step A) :=
      ((σ.afterAssert e1).map fun σ' => [.part D ((x, v1) :: σ') e2 (l.kid 1) call]).getD []
    match e1 with
    -- a `requires` check (`Binding.withRequires`): reported at the call that breaks it
    | .assert c =>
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
             -- The check isn't in a body diagnosed at a call (`Step.body`). It is in the body
             -- of a recursive function, analyzed once with the values of all its calls, which
             -- the summary joins (`n` in [-1, 10] for `sum(10)` and `sum(n - 1)`). No call
             -- is known to break the `requires`. So the message has the kind `.other`, and
             -- `prove` doesn't print it.
             | none => msg l s!"a call may break {req} ({values})"]
          else []
        [.part D σ c (l.kid 0 |>.kid 0) call, .msgs broken] ++ after call
      -- the check of `a % b` in C (`Var.rem`): its message says which case fails
      else if x == Var.rem && (aevalExt H σ c).ff then
        [.part D σ c (l.kid 0 |>.kid 0) call,
         .msgs [msg l s!"{snippet code e2 l}: may be `INT_MIN % -1`, whose quotient doesn't \
           fit in an `int` (undefined in C)"]] ++ after call
      -- the read of a C local that may not be set (`Var.uninit`): `e2` is the local
      else if x == Var.uninit && (aevalExt H σ c).ff then
        [.part D σ c (l.kid 0 |>.kid 0) call,
         .msgs [msg l s!"{snippet code e2 l} may be read before it is set"]] ++ after call
      -- the end of a C function that returns a value (`Var.noReturn`), reached: no result
      else if x == Var.noReturn then
        [.msgs [msg l "the function may end here without `return`"]]
      else .part D σ e1 (l.kid 0) call :: after call
    | _ =>
      -- a function defined by `let` that isn't recursive: its body is diagnosed at its calls,
      -- in their contexts. The join points of C are diagnosed here: their calls aren't in
      -- the file.
      let (xs, body, lb) := Inline.lamsOf e1 (l.kid 0)
      -- `let x = y`, where `y` is a function of `D`: the calls of `x` are calls of `y`
      let alias := match e1 with
        | .var y => D.lookup y
        | _ => none
      if let some d := alias then
        ((σ.afterAssert e1).map fun σ' =>
          [.part ((x, d) :: D) ((x, v1) :: σ') e2 (l.kid 1) call]).getD []
      else if !xs.isEmpty && !joins.contains x then
        let D' := (x, ⟨xs, body, lb, σ, key⟩) :: D
        ((σ.afterAssert e1).map fun σ' => [.part D' ((x, v1) :: σ') e2 (l.kid 1) call]).getD []
      else match Overflow.intType? e with
      -- a check that `Overflow.check` adds: its message is about the operation `e1`
      | some t =>
        [.part D σ e1 (l.kid 0) call,
         .msgs (if ((σ.afterAssert e1).map fun σ' => mayFailExt H ((x, v1) :: σ') e2).getD false
           then [msg l s!"{snippet code e1 (l.kid 0)}: may overflow {t.describe} (result: {v1})"]
           else [])]
      | none => .part D σ e1 (l.kid 0) call :: after call
  | σ, .lam x b, l => bodyStep H D σ x b (l.kid 0)
  | σ, e@(.app f a), l =>
    let (g, args) := Inline.spine e l
    -- a call of a function of `D` with all its arguments, and the summary that it uses
    let used := match g with
      | .var h => (D.lookup h).bind fun d =>
        if d.params.length == args.length then
          (usedSummary (σ.get h).sums (args.map fun (a : LExpr) => aevalExt H σ a.expr)).map
            (h, d, ·)
        else none
      | _ => none
    match used with
    | some (h, d, i, S) =>
      -- the body, with the parameters in the context that the call uses
      let env := (d.params.zip (S.pre :: S.rest)).foldl
        (fun acc (y, P) => (y, AVal.ofFlat P) :: acc) d.σ
      args.map (fun (a : LExpr) => (Step.part D σ a.expr a.loc call : Step A)) ++
        (if S.fails then
          [Step.body (d.key ++ [h.id, i, l.span.start, l.span.stop]) D env d.body d.loc l.span
            [msg l s!"{snippet code e l}: the function called may fail"]]
         else [])
    | none =>
    let vf := aevalExt H σ f
    let va := aevalExt H σ a
    -- a call of a join point of C isn't in the file: its failures are reported inside it
    let join := match f with
      | .var g => joins.contains g
      | _ => false
    [.part D σ f (l.kid 0) call, .part D σ a (l.kid 1) call,
     .msgs (if callMayFail vf va && !join then [msg l s!"{snippet code e l}: {callReason vf va}"]
       else [])]
  | σ, .letand f x b r, l =>
    let fs := (Expr.letand f x b r).group.1
    let σg := letandEnv false true H σ f x b r
    -- the bodies, assuming that the functions of the group don't fail (as in `mayFail`)
    let σb := noFails fs σg
    let rejected :=
      if (σg.get f).sum.isNone then
        [msg l s!"{", ".intercalate (fs.map (s!"`{·.1}`"))}: the result of a body is not in \
          its claimed result, so the calls of these functions are unknown"]
      else []
    bodyStep H D σb x b (l.kid 0) ++ [.msgs rejected] ++ chainSteps H D call σb σg r (l.kid 1)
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
    bodyStep H D ((f, AVal.summary S) :: σ) x b (l.kid 0) ++
      [.msgs rejected, .part D ((f, vf) :: σ) e2 (l.kid 1) call]
  | σ, .ite c t e, l =>
    let vc := aevalExt H σ c
    [.part D σ c (l.kid 0) call,
     .msgs (if vc.within Flat.anyBool then []
       else [msg (l.kid 0) s!"{snippet code c (l.kid 0)} may not be a boolean ({vc})"])] ++
      (if vc.tt then ((σ.assume c true).map fun σ' => [.part D σ' t (l.kid 1) call]).getD []
       else []) ++
      (if vc.ff then ((σ.assume c false).map fun σ' => [.part D σ' e (l.kid 2) call]).getD []
       else [])
  | σ, e@(.assert c), l =>
    let vc := aevalExt H σ c
    [.part D σ c (l.kid 0) call,
     .msgs (if !vc.within Flat.anyBool then
         [msg l s!"{snippet code e l}: the condition may not be a boolean ({vc})"]
       else if vc.ff then [msg l s!"{snippet code e l} may fail"]
       else [])]
  | σ, e@(.matchList s n x xs c), l =>
    let vs := aevalExt H σ s
    [.part D σ s (l.kid 0) call,
     .msgs (if vs.within Flat.listV then []
       else [msg l s!"{snippet code e l}: may not match a list ({vs})"])] ++
      (if vs.mayBeNilI then [.part D σ n (l.kid 1) call] else []) ++
      (if vs.headsI.leq Flat.bot then []
       else [.part D ((xs, vs.tailsI) :: (x, AVal.ofFlat vs.headsI) :: σ) c (l.kid 2) call])
  -- the store (as in `mayFailExt`)
  | σ, e@(.ref site v), l =>
    [.part D σ v (l.kid 0) call, .msgs (writeMsgs l e [site] (aevalExt H σ v))]
  | σ, e@(.deref r), l =>
    let ar := aevalExt H σ r
    [.part D σ r (l.kid 0) call,
     .msgs (if ar.refsOnly then [] else [msg l s!"{snippet code e l}: may not be a ref ({ar})"])]
  | σ, e@(.assign r v), l =>
    let ar := aevalExt H σ r
    [.part D σ r (l.kid 0) call, .part D σ v (l.kid 1) call,
     .msgs (if ar.refsOnly then writeMsgs l e ar.refs (aevalExt H σ v)
       else [msg l s!"{snippet code e l}: may not be a ref ({ar})"])]
  | σ, e@(.alloc site n v), l =>
    let an := aevalExt H σ n
    [.part D σ n (l.kid 0) call, .part D σ v (l.kid 1) call,
     .msgs ((if !an.within Flat.ints then
         [msg l s!"{snippet code e l}: the length may not be an integer ({an})"]
       else if (cmpLe (const 0) an.int).2 then
         [msg l s!"{snippet code e l}: the length may be negative ({an})"]
       else if !an.flat.leq (H.len site) then
         [msg l s!"{snippet code e l}: the length ({an}) is not in the hint `!{site}.length` \
           ({H.len site})"]
       else []) ++
      writeMsgs l e [site] (aevalExt H σ v))]
  | σ, e@(.get a i), l =>
    [.part D σ a (l.kid 0) call, .part D σ i (l.kid 1) call,
     .msgs (accessMsgs l e (aevalExt H σ a) (aevalExt H σ i))]
  | σ, e@(.set a i v), l =>
    let aa := aevalExt H σ a
    [.part D σ a (l.kid 0) call, .part D σ i (l.kid 1) call, .part D σ v (l.kid 2) call,
     .msgs (match accessMsgs l e aa (aevalExt H σ i) with
       | [] => writeMsgs l e aa.arrs (aevalExt H σ v)
       | ms => ms)]
  | σ, e@(.len a), l =>
    let aa := aevalExt H σ a
    [.part D σ a (l.kid 0) call,
     .msgs (if aa.arrsOnly then [] else [msg l s!"{snippet code e l}: may not be an array ({aa})"])]
  | σ, e@(.listLen a), l =>
    let va := aevalExt H σ a
    [.part D σ a (l.kid 0) call,
     .msgs (if va.within Flat.listV then [] else [msg l s!"{snippet code e l}: may not be a list ({va})"])]
  -- exceptions (as in `mayFailExt`)
  | σ, .ctor _ a, l => [.part D σ a (l.kid 0) call]
  | σ, e@(.raise v), l =>
    let vv := aevalExt H σ v
    [.part D σ v (l.kid 0) call,
     .msgs (if vv.ctorsOnly then []
       else [msg l s!"{snippet code e l}: may not raise an exception ({vv})"])]
  | σ, .tryw a k h, l =>
    let ea := raisesExt H σ a
    .part D σ a (l.kid 0) call ::
      (if ea.leq Flat.bot then [] else [.part D ((k, AVal.ofFlat ea) :: σ) h (l.kid 1) call])
  | σ, e@(.ctorCase s c x h m), l =>
    let vs := aevalExt H σ s
    [.part D σ s (l.kid 0) call,
     .msgs (if vs.ctorsOnly then []
       else [msg l s!"{snippet code e l}: may not match an exception or a constructor ({vs})"])] ++
      (if vs.mayBeCtor c then [.part D (hitEnv σ s vs c x) h (l.kid 1) call] else []) ++
      (if vs.mayBeOtherCtor c then [.part D (σ.bind s (vs.withoutCtor c)) m (l.kid 2) call]
       else [])
  -- records (as in `mayFailExt`)
  | σ, e@(.field a i), l =>
    let va := aevalExt H σ a
    [.part D σ a (l.kid 0) call,
     .msgs (if va.hasField i then []
       else [msg l s!"{snippet code e l}: may not be a record with a field {i} ({va})"])]
  | σ, e@(.setField a i v), l =>
    let va := aevalExt H σ a
    [.part D σ a (l.kid 0) call, .part D σ v (l.kid 1) call,
     .msgs (if va.hasField i then []
       else [msg l s!"{snippet code e l}: may not be a record with a field {i} ({va})"])]
  -- `record fs`: the messages of its fields
  | σ, .record fs, l => fs.mapIdx fun i f => .part D σ f (l.kid i) call
where
  /-- `m`, after the position of `l` if `place` prints one. -/
  msg (l : Loc) (m : String) (kind : MsgKind := .other) : Msg := atSpan l.span m kind
  /-- `m`, after the position `sp` if `place` prints one. -/
  atSpan (sp : Span) (m : String) (kind : MsgKind := .other) : Msg :=
    let p := place sp
    { kind, span := sp, text := if p.isEmpty then m else s!"{p}: {m}" }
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

/-- The messages of each body diagnosed at a call, by key (`Step.body`). -/
abbrev Memo := StateM (Std.HashMap (List Nat) (List Msg))

/-- The messages for `e`, analyzed in `σ`. `call`: the call whose body `e` is in, where a
    broken `requires` is reported. `D`: the functions defined by `let` around `e`. `key`: the
    body `e` is in. `joins`: the join points of C. -/
partial def diagnoseM (H : Hints A) (joins : List Var) (place code : Span → String)
    (call : Option Span) (D : List (Var × FnDef A)) (key : List Nat) (σ : AEnv A) (e : Expr)
    (l : Loc) : Memo (List Msg) := do
  let mut out := []
  for st in steps H joins place code call D key σ e l do
    match st with
    | .part D' σ' e' l' call' =>
      out := out ++ (← diagnoseM H joins place code call' D' key σ' e' l')
    | .body k D' σ' e' l' sp fallback =>
      let ms ← match (← get).get? k with
        | some ms => pure ms
        | none => do
          let ms ← diagnoseM H joins place code (some sp) D' k σ' e' l'
          modify (·.insert k ms)
          pure ms
      -- the messages name the call. A message at the call itself already shows it, and a
      -- message of a body called inside already names that call: the innermost one.
      let suffix := match code sp with
        | "" => ""
        | s => s!" (in the call `{s}`)"
      let ms := ms.map fun m =>
        if m.span == sp || m.named then { m with named := true }
        else { m with text := m.text ++ suffix, named := true }
      out := out ++ (if ms.isEmpty then fallback else ms)
    | .msgs ms => out := out ++ ms
  -- each message once: the bodies of several calls may give the same messages
  return out.eraseDups

/-- The messages for the program `e` (see `diagnoseM`). -/
def diagnose (H : Hints A) (joins : List Var) (place code : Span → String) (σ : AEnv A)
    (e : Expr) (l : Loc) : List Msg :=
  (diagnoseM H joins place code none [] [] σ e l).run' {}
/-- The message for the top-level item `e`, if it may raise an exception that isn't
    caught. -/
def uncaughtItem (H : Hints A) (place code : Span → String) (σ : AEnv A) (e : Expr) (l : Loc) :
    List Msg :=
  let r := raisesExt H σ e
  if r.leq Flat.bot then []
  else
    let p := place l.span
    let m := s!"{snippet code e l}: may raise an exception that isn't caught ({r})"
    [{ kind := .other, span := l.span, text := if p.isEmpty then m else s!"{p}: {m}" }]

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
    (`Expr.group`). `σ` has the functions of the group. -/
def uncaughtAfter (H : Hints A) (place code : Span → String) (σ : AEnv A) :
    Expr → Loc → List Msg
  | .letand _ _ _ r, l => uncaughtAfter H place code σ r (l.kid 1)
  | .letrec _ _ _ e2, l => uncaught H place code σ e2 (l.kid 1)
  | _, _ => []

end

/-- What the analysis uses that isn't proved yet. -/
def unprovedParts : String :=
  "the inlining of the calls that get a function as an argument, the calls on literals \
    that are run, and the analysis of arrays, refs, exceptions and the elements of \
    lists, aren't proved yet"

/-- What `diva analyze` says when the program can't fail, but only the parts of the
    analysis that aren't proved yet (`unprovedParts`) show it. -/
def unprovedSafe : String := s!"no runtime error found, but not proved: {unprovedParts}"

/-- The program that the unproved analysis reads (`Inline.expand`), with its hints. -/
def unprovedHints (σ : AEnv A) (e : Expr) (fixed : Hints A := []) (l : Loc := default)
    (fuel : Option Nat := none) : LExpr × Hints A :=
  let e' := Inline.expand .fnArgs [] [] fuel [] e l
  (e', inferHints σ e'.expr fixed (ext := true))

/-- Whether the unproved analysis (`mayFailExt`) says that `e` may fail. -/
def mayFailUnproved (σ : AEnv A) (e : Expr) (fixed : Hints A := [])
    (fuel : Option Nat := none) : Bool :=
  let (e', HS) := unprovedHints σ e fixed (fuel := fuel)
  mayFailExt HS σ e'.expr

/-- The lines of the messages `ms`: each text once, then the lines that `excerpt` gives
    for its span (the source line, with `^` under the code). A copy of a function gives
    its messages again: they are kept once. -/
def lines (excerpt : Span → List String) (ms : List Msg) : List String :=
  let once := ms.foldl (init := []) fun acc m =>
    if acc.any (·.text == m.text) then acc else acc ++ [m]
  once.flatMap fun m => m.text :: excerpt m.span

/-- What `diva analyze` prints for `e`. If the checker `mayFail` proves that `e` can't fail,
    it says so. Otherwise it lists the places where the unproved `mayFailExt` says `e` may
    fail or raise an uncaught exception, or gives `unprovedSafe`. `σ`: the values of the
    free names of `e` (`[]` for a program). `fixed`: hints used as they are, but still
    checked. `place`, `code` and `excerpt` print a span, its text and the lines under a
    message. `fuel` is for `unprovedHints`. `joins` are the join
    points of C (`Program.joins`), for `diagnose`. -/
def report (σ : AEnv A) (e : Expr) (fixed : Hints A := []) (l : Loc := default)
    (place : Span → String := fun _ => "") (code : Span → String := fun _ => "")
    (fuel : Option Nat := none) (joins : List Var := [])
    (excerpt : Span → List String := fun _ => []) : List String :=
  -- the hints that the checker can confirm, then those of the analysis that isn't proved
  let H := inferHints σ e fixed
  let (⟨e', l'⟩, HS) := unprovedHints σ e fixed l fuel
  if !mayFail H σ e then ["no runtime error is possible"]
  else if mayFailExt HS σ e' then
    let ds := diagnose HS joins place code σ e' l' ++ uncaught HS place code σ e' l'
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
    (fuel : Option Nat := none) (joins : List Var := [])
    (excerpt : Span → List String := fun _ => []) : List String :=
  let (⟨e', l'⟩, HS) := unprovedHints σ e [] l fuel
  let ds := (diagnose HS joins place code σ e' l').filter (·.kind == .requires)
  lines excerpt ds

end Diva.Report
