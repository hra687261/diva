import Lean.Data.Json
import Diva.Frontend.Overflow
import Diva.Frontend.Resolve
import Diva.Frontend.Acsl
import Diva.Transform.Inline

/-!
# The C frontend (trusted)

`diva c CMD file.c` runs clang (`clang -Xclang -ast-dump=json -fsyntax-only`), which
parses and type-checks the file, and prints its tree in JSON. `translate` translates the
tree to the items of DIVA's core language, with their positions, as the OCaml frontend
does. The program is the functions of the file, then the body of `main`.

The C that is supported, so far: functions on integers, locals, global
variables, arrays of `int`s, assignments, `if`, loops, `return`, `break`, `continue`, and
integer expressions. A signed overflow is a runtime error. Unsigned integers wrap around,
and so do conversions, unless `Checks` asks to check them. Anything else is rejected,
with its position.
-/

namespace Diva.C

open Lean (Json)

/-! ## The tree of clang -/

/-- The field `k` of the node `t`, if it has one. -/
def field (t : Json) (k : String) : Option Json := (t.getObjVal? k).toOption

/-- The string field `k` of `t`. -/
def str (t : Json) (k : String) : Option String := (field t k).bind (·.getStr?.toOption)

/-- The kind of the node `t`, such as `FunctionDecl` or `BinaryOperator`. -/
def kind (t : Json) : String := (str t "kind").getD ""

/-- The children of `t`. -/
def inner (t : Json) : List Json :=
  match field t "inner" with
  | some (.arr a) => a.toList
  | _ => []

/-- The id of a declaration in clang's tree. A name of C refers to its declaration by its
    id. -/
abbrev DeclId := Nat

/-- The number written in hexadecimal by `s`, such as `0x1f`. -/
def hexNat? (s : String) : Option Nat := do
  guard (s.startsWith "0x" && s.length > 2)
  (s.toList.drop 2).foldlM (init := 0) fun n c =>
    if c.isDigit then some (16 * n + (c.toNat - '0'.toNat))
    else if 'a' ≤ c && c ≤ 'f' then some (16 * n + (c.toNat - 'a'.toNat + 10))
    else none

/-- The id of the declaration `t`. clang writes it in hexadecimal: `"0x55d0c8a3e1a8"`. -/
def declId? (t : Json) : Option DeclId := (str t "id").bind hexNat?

/-- The id of the declaration that `t` refers to, if `t` is a name (`DeclRefExpr`). -/
def refId? (t : Json) : Option DeclId := (field t "referencedDecl").bind declId?

/-- The C type of `t`, as clang writes it: `int`, or `int (int, int)` for a function. A
    typedef is replaced by its type (`desugaredQualType`). clang keeps the typedefs in the
    type of a function. -/
def qualType (t : Json) : String :=
  let ty := field t "type"
  ((ty.bind (str · "desugaredQualType")).orElse fun _ => ty.bind (str · "qualType")).getD ""

/-- The position `p` of clang, or, for a position in a macro, where the macro is used
    (`expansionLoc`, not `spellingLoc`, where it is defined). -/
def expansion (p : Json) : Json := (field p "expansionLoc").getD p

/-- The part of the file of `t`: from the start of its first token to the end of its last
    token. In a macro, it is where the macro is used. -/
def span (t : Json) : Span :=
  let pos (k : String) := ((field t "range").bind (field · k)).map expansion
  let nat (p : Option Json) (k : String) := (p.bind (field · k)).bind (·.getNat?.toOption)
  let start := (nat (pos "begin") "offset").getD 0
  let last := (nat (pos "end") "offset").getD start
  ⟨start, last + (nat (pos "end") "tokLen").getD 0⟩

/-- The span of the last token of `t`: the `}` of a block. -/
def endSpan (t : Json) : Span :=
  let pos := ((field t "range").bind (field · "end")).map expansion
  let nat (k : String) := (pos.bind (field · k)).bind (·.getNat?.toOption)
  let last := (nat "offset").getD (span t).start
  ⟨last, last + (nat "tokLen").getD 0⟩

/-- The id `id` of the `n`-th file of a program of several files (see `relocate`). -/
def relocateId (n id : Nat) : Nat := id + n * 2 ^ 64

/-- The tree `t` of the `n`-th file of a program of several files, where the file starts
    at the byte `base` of the program's text. Each position moves by `base` bytes.
    clang reads each file separately, so two files may use the same id for two
    declarations. Each id moves by `n * 2^64` to tell them apart (`relocateId`). -/
partial def relocate (n base : Nat) : Json → Json
  | .obj kvs => Json.mkObj (kvs.toList.map fun (k, v) => (k,
    match k, v.getNat?.toOption, v.getStr?.toOption.bind hexNat? with
    | "offset", some off, _ => .num (off + base)
    | "id", _, some id | "referencedMemberDecl", _, some id =>
      .str ("0x" ++ String.ofList (Nat.toDigits 16 (relocateId n id)))
    | _, _, _ => relocate n base v))
  | .arr ts => .arr (ts.map (relocate n base))
  | t => t

/-! ## The translation -/

/-- The translation, which may stop on C that isn't supported: at the span of the code,
    with a message. -/
abbrev M := Except (Span × String)

/-- Stop on the node `t`, which DIVA doesn't support: `what` says what it is. -/
def unsupported (t : Json) (what : String) : M α :=
  throw (span t, s!"DIVA doesn't support {what}")

/-- `e` with the positions of `t`, and `kids` as its sub-expressions. -/
def node (t : Json) (e : Src.Expr) (kids : List Src.LExpr) : Src.LExpr :=
  ⟨e, .node (span t) (kids.map (·.loc))⟩

/-- An annotation `/*@ loop invariant ... */` in the body of a function. -/
structure Annot where
  /-- The byte of the code just after the annotation. -/
  next : Nat
  /-- The byte of the annotation. -/
  start : Nat
  /-- The invariants of the annotation, parsed but not checked yet (`invariantsOf`). -/
  invariants : List Acsl.Term

/-- A type of C, read once from clang's text of the type (`Env.cType?`). -/
inductive CType where
  | int (t : IntType)
  /-- An array of `int`s: `int[n]` has the length `some n`. A parameter `int a[]` or
      `int *a` has the length `none`: the caller gives the array. -/
  | array (len : Option Nat)
  /-- A struct, by the id of its declaration: the key of `Env.structs`. -/
  | struct (id : DeclId)
  | void
  deriving Inhabited, BEq

/-- A field of a struct: the id of its declaration, its name, and its C type (`none` for a
    type that DIVA doesn't support, such as a pointer). -/
structure Field where
  id : DeclId
  name : String
  ty : Option CType

/-- A struct: its name (`struct point`, or `P` for `typedef struct { ... } P`), and its
    fields in order. -/
structure Struct where
  name : String
  fields : List Field

/-- A local or a global array: its name in the core language, and its type. -/
structure Local where
  name : String
  ty : CType
  /-- For an `int` or struct local declared without a value, and maybe not set since: the
      name of its flag `%set_x`, which says if `x` has a value. For a struct, it is the
      struct of the flags of its fields. For an array declared without a value, or an
      array parameter, it is the array of the flags of its elements. Each read checks it. -/
  flag : Option String := none

/-- The names in the core language of the locals `ls`, each followed by its flag. -/
def Local.names (ls : List Local) : List String :=
  ls.flatMap fun l => l.name :: l.flag.toList

/-- The checks of operations that C defines but that are often bugs. Off by default. -/
structure Checks where
  /-- `--unsigned-overflow-check`: an `unsigned` overflow fails, instead of wrapping. -/
  unsigned : Bool := false
  /-- `--conversion-check`: a conversion to a type where the value doesn't fit fails. -/
  conversion : Bool := false

/-- What the code can refer to. -/
structure Env where
  /-- The checks asked for on the command line. -/
  checks : Checks := {}
  /-- The locals and the global arrays in scope, by the id of their declaration. -/
  locals : List (DeclId × Local) := []
  /-- The global variables other than arrays, by id, with their name. The global variable
      `x` is a ref `x` of the core language: a read of `x` is `!x`, and `x = e` is
      `x := e`. -/
  refs : List (DeclId × String) := []
  /-- The functions defined before the code, and the function of the code: the code can
      call them. A function has its name of C in the core language. -/
  fns : List String := []
  /-- The annotations in the body of the function (`loopAnnots`). -/
  annots : List Annot := []
  /-- The structs, by the id of their declaration. -/
  structs : List (DeclId × Struct) := []
  /-- The struct that each text of a type names, as clang writes it: `struct point`, or `P`
      for `typedef struct { ... } P`. Only `cType?` reads it. -/
  tags : List (String × DeclId) := []
  /-- The type of each typedef, by its name. It is resolved where the typedef is declared,
      so it never names a typedef. -/
  typedefs : List (String × CType) := []
-- TODO: list should probably be replaced by maps/patricia-trees

/-- The operator of the C operator `op`, on `int`s. -/
def arith : String → Option BinOp
  | "+" => some .add | "-" => some .sub | "*" => some .mul | "/" => some .div
  | "%" => some .mod
  | _ => none

/-- `e`, the operation `op` of the node `t`, with the check that its result fits in the
    type `ty` (`Overflow.wrap`): a signed overflow is undefined behaviour in C. -/
def checked (t : Json) (ty : IntType) (op : BinOp) (e : Src.LExpr) : Src.LExpr :=
  if Overflow.mayOverflow op then Overflow.wrap ty e (span t) else e

/-- `a % b` in the signed type `ty`, with the check that `a / b` fits: C leaves `a % b`
    undefined otherwise, which is `MIN % -1`. So `a % b` is
    `let %a = a in let %b = b in assert (if %a = MIN then %b <> -1 else true); %a mod %b`. -/
def remChecked (t : Json) (ty : IntType) (a b : Src.LExpr) : Src.LExpr :=
  let leaf (e : Src.Expr) : Src.LExpr := ⟨e, .leaf (span t)⟩
  let letin (x : String) (e rest : Src.LExpr) := node t (.letin x e.expr rest.expr) [e, rest]
  -- `%a = MIN`
  let isMin := node t (.binop .eq (.var "%a") (.int ty.min)) [leaf (.var "%a"), leaf (.int ty.min)]
  -- `%b <> -1`
  let notM1 := node t (.binop .ne (.var "%b") (.int (-1))) [leaf (.var "%b"), leaf (.int (-1))]
  -- `assert (if %a = MIN then %b <> -1 else true)`
  let ok := node t (.ite isMin.expr notM1.expr (.bool true)) [isMin, notM1, leaf (.bool true)]
  let check := node t (.assert ok.expr) [ok]
  -- `%a mod %b`, after the check
  let rem := node t (.binop .mod (.var "%a") (.var "%b")) [leaf (.var "%a"), leaf (.var "%b")]
  -- `a` and `b` are computed once, before the check
  letin "%a" a (letin "%b" b (letin Overflow.remMark check rem))

/-- The comparison of C `op`, on `int`s: its result is a boolean of the core language. -/
def cmp : String → Option BinOp
  | "<" => some .lt | "<=" => some .le | ">" => some .gt | ">=" => some .ge
  | "==" => some .eq | "!=" => some .ne
  | _ => none

/-- The name of the function that `t` refers to, with the conversion of clang around it. -/
partial def calleeName (t : Json) : Option String :=
  match kind t, inner t with
  | "ImplicitCastExpr", [a] => calleeName a
  | "DeclRefExpr", [] =>
    let d := field t "referencedDecl"
    if (d.bind (str · "kind")) == some "FunctionDecl" then d.bind (str · "name") else none
  | _, _ => none

/-- The node `t` is a condition of C: a comparison, `&&`, `||` or `!`. Its value is `0` or
    `1`, and `cond` gives it as a boolean. -/
def isCond (t : Json) : Bool :=
  match kind t, str t "opcode" with
  | "BinaryOperator", some op => (cmp op).isSome || op == "&&" || op == "||"
  | "UnaryOperator", some "!" => true
  | _, _ => false

/-- The children of `t`, if `t` is a node of the kind `k`. -/
def kids? (k : String) (t : Json) : Option (List Json) :=
  if kind t == k then some (inner t) else none

/-- The condition `c` of `assert(c)` from `<assert.h>`, if `t` is its expansion by glibc:
    `((void) sizeof ((c) ? 1 : 0), __extension__ ({ if (c) ; else __assert_fail(...); }))`. -/
def assertCond? (t : Json) : Option Json := do
  let [comma] ← kids? "ParenExpr" t | none
  guard (str comma "opcode" == some ",")
  let [cast, ext] ← kids? "BinaryOperator" comma | none
  let [size] ← kids? "CStyleCastExpr" cast | none
  guard (kind size == "UnaryExprOrTypeTraitExpr")
  guard (str ext "opcode" == some "__extension__")
  let [se] ← kids? "UnaryOperator" ext | none
  let [block] ← kids? "StmtExpr" se | none
  let [s] ← kids? "CompoundStmt" block | none
  let [c, skip, fail] ← kids? "IfStmt" s | none
  guard (kind skip == "NullStmt")
  let callee :: _ ← kids? "CallExpr" fail | none
  guard (calleeName callee == some "__assert_fail")
  return c

/-- `if c then a else b`, with the positions of `t`. -/
def ite (t : Json) (c a b : Src.LExpr) : Src.LExpr := node t (.ite c.expr a.expr b.expr) [c, a, b]

/-- The boolean `b`, with the positions of `t`. -/
def bool (t : Json) (b : Bool) : Src.LExpr := ⟨.bool b, .leaf (span t)⟩

/-- The integer `v`, with the positions of `t`. -/
def int (t : Json) (v : Int) : Src.LExpr := ⟨.int v, .leaf (span t)⟩

/-- The integer type of the C type `ty`. `char` is signed, as on x86-64. -/
def intType? : String → Option IntType
  | "char" | "signed char" => some { bits := 8 }
  | "unsigned char" => some { bits := 8, signed := false }
  | "short" => some { bits := 16 }
  | "unsigned short" => some { bits := 16, signed := false }
  | "int" => some .int32
  | "unsigned int" => some .uint32
  | "long" | "long long" => some .int64
  | "unsigned long" | "unsigned long long" => some { bits := 64, signed := false }
  | _ => none

/-- The integer type of the result of `f`, if `f` is `abs`, `labs` or `llabs` of
    `<stdlib.h>`. -/
def absType? : String → Option IntType
  | "abs" => some .int32
  | "labs" | "llabs" => some .int64
  | _ => none

/-- `e` modulo `2^n`, from `0` to `2^n - 1`, where `lo` is the smallest value of `e`:
    `(e + 2^n) mod 2^n` if `lo` is at least `-2^n`, else `((e mod 2^n) + 2^n) mod 2^n`
    (`mod` has the sign of `e`). -/
def modulo (t : Json) (n : Nat) (lo : Int) (e : Src.LExpr) : Src.LExpr :=
  let m := int t (2 ^ n)
  let e := if lo ≥ -2 ^ n then e else node t (.binop .mod e.expr m.expr) [e, m]
  let sum := node t (.binop .add e.expr m.expr) [e, m]
  node t (.binop .mod sum.expr m.expr) [sum, m]

/-- `a op b` in the type `ty`: checked if `ty` is signed or `checks.unsigned`, else modulo
    `2^n`. -/
def arithOp (checks : Checks) (t : Json) (ty : IntType) (op : BinOp) (a b : Src.LExpr) :
    Src.LExpr :=
  let e := node t (.binop op a.expr b.expr) [a, b]
  if ty.signed then
    if op == .mod then remChecked t ty a b else checked t ty op e
  else if op == .div || op == .mod then e
  else if checks.unsigned then checked t ty op e
  else modulo t ty.bits (-ty.max) e

/-- `a << k` or `a >> k` (`left` is `true` for `<<`) in the type `ty`, for a constant `k`.
    A shift by a negative `k`, or by at least the width of `ty`, fails: it is undefined.
    - `a << k` is `a * 2^k`, checked as `*` is. A negative `a` of a signed type fails,
      because it is undefined too.
    - `a >> k` is `a / 2^k`, rounded down, as clang does for a negative `a`. -/
def shift (checks : Checks) (t : Json) (ty : IntType) (left : Bool) (a : Src.LExpr) (k : Int) :
    Src.LExpr :=
  let x : Src.LExpr := ⟨.var "%s", .leaf (span t)⟩
  let zero := int t 0
  let nonneg := node t (.binop .le zero.expr x.expr) [zero, x]
  let m := int t (2 ^ k.toNat)
  -- `let %s = a in body`
  let bind (body : Src.LExpr) := node t (.letin "%s" a.expr body.expr) [a, body]
  if k < 0 || ty.bits ≤ k then
    let f := bool t false
    node t (.assert f.expr) [f]
  else if left then
    if !ty.signed then arithOp checks t ty .mul a m
    else
      let check := node t (.assert nonneg.expr) [nonneg]
      let r := arithOp checks t ty .mul x m
      bind (node t (.letin "_" check.expr r.expr) [check, r])
  else if !ty.signed then node t (.binop .div a.expr m.expr) [a, m]
  else
    -- `/` rounds toward `0`. For `%s < 0`, `(%s - (2^k - 1)) / 2^k` rounds down.
    let down := int t (2 ^ k.toNat - 1)
    let low := node t (.binop .sub x.expr down.expr) [x, down]
    let neg := node t (.binop .div low.expr m.expr) [low, m]
    let pos := node t (.binop .div x.expr m.expr) [x, m]
    bind (ite t nonneg pos neg)

/-- `e` converted from `src` to `dst`. With `checks.conversion`, a value that doesn't fit in
    `dst` fails. Else it is taken modulo `2^n`, then, if `dst` is signed, a value above
    its `max` is `e - 2^n`, as in clang and gcc. -/
def convert (checks : Checks) (t : Json) (src dst : IntType) (e : Src.LExpr) : Src.LExpr :=
  -- every value of `src` fits in `dst`
  if dst.min ≤ src.min && src.max ≤ dst.max then e
  else if checks.conversion then Overflow.wrap dst e (span t)
  else
    let m : Int := 2 ^ dst.bits
    let u := if 0 ≤ src.min && src.max < m then e else modulo t dst.bits src.min e
    if !dst.signed then u
    else
      -- `let %c = u in if %c <= max then %c else %c - 2^n`
      let c : Src.LExpr := ⟨.var "%c", .leaf (span t)⟩
      let max := int t dst.max
      let mm := int t m
      let small := node t (.binop .le c.expr max.expr) [c, max]
      let big := node t (.binop .sub c.expr mm.expr) [c, mm]
      let v := node t (.ite small.expr c.expr big.expr) [small, c, big]
      node t (.letin "%c" u.expr v.expr) [u, v]

/-- The length of the C type `ty` if it is an array of `int`s of constant length: `3` for
    `int[3]`. -/
def arrayLength (ty : String) : Option Nat :=
  if ty.startsWith "int[" && ty.endsWith "]" then
    ((ty.drop 4).dropEnd 1).toString.toNat?
  else none

/-- The C type that clang writes `s`, such as `int`, `int[3]`, `struct point` or a typedef.
    It is the one function that reads clang's text of a type. -/
def Env.cType? (env : Env) (s : String) : Option CType :=
  if let some t := intType? s then some (.int t)
  else if s == "void" then some .void
  else if s == "int *" || s == "const int *" then some (.array none)
  else if let some n := arrayLength s then some (.array (some n))
  else if let some id := env.tags.lookup s then some (.struct id)
  else env.typedefs.lookup s

/-- The C type of the node `t` of clang's tree. -/
def Env.typeOf? (env : Env) (t : Json) : Option CType := env.cType? (qualType t)

/-- The local array, global array, or array parameter that `t` refers to. In `a[i]`, clang writes `a` as a pointer to its first element
    (`ArrayToPointerDecay`). For an array parameter, `a` is the value of the parameter
    (`LValueToRValue`). -/
partial def arrayLocal? (env : Env) (t : Json) : Option Local :=
  match kind t, str t "castKind", inner t with
  | "ImplicitCastExpr", some "ArrayToPointerDecay", [a] => arrayLocal? env a
  | "ImplicitCastExpr", some "LValueToRValue", [a] => arrayLocal? env a
  | "ParenExpr", _, [a] => arrayLocal? env a
  | "DeclRefExpr", _, [] => do
    let l ← (refId? t).bind (List.lookup · env.locals)
    if let .array _ := l.ty then some l else none
  | _, _, _ => none

/-- The name in the core language of the global variable that `t` refers to (`Env.refs`). -/
partial def globalRef? (env : Env) (t : Json) : Option String :=
  match kind t, inner t with
  | "DeclRefExpr", [] => (refId? t).bind (List.lookup · env.refs)
  | "ParenExpr", [a] => globalRef? env a
  | _, _ => none

/-- `!x`, the value of the global variable `x`, with the positions of `t`. -/
def deref (t : Json) (x : String) : Src.LExpr :=
  let r : Src.LExpr := ⟨.var x, .leaf (span t)⟩
  node t (.deref r.expr) [r]

/-- `let %uninit = assert c in v`, at `t`: the read `v` of a local that may not be set
    (`Local.flag`), with the check `c` that it is. -/
def checkedRead (t : Json) (c v : Src.LExpr) : Src.LExpr :=
  let check := node t (.assert c.expr) [c]
  node t (.letin Var.uninit.name check.expr v.expr) [check, v]

/-- The value of the `int` local `l`, read at `t`. A local with a flag (`Local.flag`) is
    read with the check that it has a value: `let %uninit = assert %set_x in x`. -/
def readLocal (t : Json) (l : Local) : Src.LExpr :=
  let x : Src.LExpr := ⟨.var l.name, .leaf (span t)⟩
  match l.flag with
  | some f => checkedRead t ⟨.var f, .leaf (span t)⟩ x
  | none => x

/-! ## Structs

A struct is the record of its fields: `{1, 2}` is `{1; 2}`, and `p.y = v;` is
`let p = {p with 1 = v}`. -/

/-- The index of the field `id`, and the number of fields of its struct. -/
def Env.field? (env : Env) (id : DeclId) : Option (Nat × Nat) :=
  env.structs.findSome? fun (_, s) => (s.fields.findIdx? (·.id == id)).map (·, s.fields.length)

/-- The index of the field read by `t` (`e.a`), and the number of fields of its struct. -/
def member? (env : Env) (t : Json) : M (Nat × Nat) := do
  if (field t "isArrow").bind (·.getBool?.toOption) == some true then
    unsupported t "`->` (no pointers yet)"
  match ((str t "referencedMemberDecl").bind hexNat?).bind env.field? with
  | some f => return f
  | none => unsupported t "this field"

/-- The type of a value of the C type `ty`: a machine integer, or the record of the types
    of the fields of a struct. -/
partial def valueTy (env : Env) : CType → Option Src.Ty
  | .int t => some (.machine t)
  | .struct id => do
    let s ← env.structs.lookup id
    return .record (← s.fields.mapM fun f => f.ty.bind (valueTy env))
  | .array _ | .void => none

/-- The fields of `ty`, if `ty` is a struct: each name with its type (`none` if DIVA
    doesn't support it). -/
def Env.fields? (env : Env) : CType → Option (List (String × Option CType))
  | .struct id => (env.structs.lookup id).map (·.fields.map fun f => (f.name, f.ty))
  | _ => none

/-- `ty` as C writes it, for messages: `int`, `unsigned char`, `int[3]`, `struct point`. -/
def Env.typeText (env : Env) : CType → String
  | .int t =>
    let base := match t.bits with
      | 8 => "char" | 16 => "short" | 64 => "long" | _ => "int"
    if t.signed then base else s!"unsigned {base}"
  | .array (some n) => s!"int[{n}]"
  | .array none => "int *"
  | .struct id => ((env.structs.lookup id).map (·.name)).getD "struct"
  | .void => "void"

/-- The struct with the fields `vs`. -/
def struct (t : Json) (vs : List Src.LExpr) : Src.LExpr :=
  node t (.record (vs.map (·.expr))) vs

/-- The field `i` of the struct `v`. -/
def fieldOf (t : Json) (v : Src.LExpr) (i : Nat) : Src.LExpr := node t (.field v.expr i) [v]

/-- The default value of the type `ty`: `0`, or a struct of zeros. -/
partial def zeroOf (env : Env) (t : Json) : CType → M Src.LExpr
  | .int _ => return int t 0
  | .struct id => match env.structs.lookup id with
    | some s => return struct t (← s.fields.mapM fun f => match f.ty with
      | some ty => zeroOf env t ty
      | none => unsupported t s!"the type of the field `{f.name}`")
    | none => unsupported t "this struct"
  | _ => unsupported t s!"a value of this type (only integers and structs)"

/-- For `x.a.b`: `x`, and the fields `b` then `a` (as in `member?`). For `x`: `x` and `[]`. -/
partial def memberPath (env : Env) (l : Json) : M (Json × List (Nat × Nat)) := do
  match kind l, inner l with
  | "MemberExpr", [a] =>
    let f ← member? env l
    let (x, fs) ← memberPath env a
    return (x, f :: fs)
  | "ParenExpr", [a] => memberPath env a
  | _, _ => return (l, [])

/-- The struct `v` with `f v.a.b` in place of `v.a.b`, for the fields `fs` of `memberPath`. -/
def setPath (t : Json) (f : Src.LExpr → Src.LExpr) : List (Nat × Nat) → Src.LExpr → Src.LExpr
  | [], v => f v
  | (i, _) :: fs, v => setPath t (fun s =>
      let w := f (fieldOf t s i)
      node t (.setField s.expr i w.expr) [s, w]) fs v

/-- `v.a.b`, for the fields `fs` of `memberPath`. -/
def pathOf (t : Json) (v : Src.LExpr) (fs : List (Nat × Nat)) : Src.LExpr :=
  fs.reverse.foldl (fun w (i, _) => fieldOf t w i) v

/-- The flags of a value of type `ty` (`Local.flag`), each `b`: a boolean, or for a
    struct the struct of the flags of its fields. -/
partial def flagsOf (env : Env) (t : Json) (b : Bool) : CType → M Src.LExpr
  | .int _ => return bool t b
  | .struct id => match env.structs.lookup id with
    | some s => return struct t (← s.fields.mapM fun f => match f.ty with
      | some ty => flagsOf env t b ty
      | none => unsupported t s!"the type of the field `{f.name}`")
    | none => unsupported t "this struct"
  | _ => unsupported t "a value of this type (only integers and structs)"

/-- The condition that all the flags `f` of a value of type `ty` hold: the value is set.
    For a struct, it is `f.0 && f.1 && ...`. -/
partial def allSet (env : Env) (t : Json) (f : Src.LExpr) : CType → M Src.LExpr
  | .int _ => return f
  | .struct id => match env.structs.lookup id with
    | some s => do
      let cs ← s.fields.zipIdx.mapM fun (fd, i) => match fd.ty with
        | some ty => allSet env t (fieldOf t f i) ty
        | none => unsupported t s!"the type of the field `{fd.name}`"
      return match cs.reverse with
        | [] => bool t true
        | c :: rest => rest.foldl (fun r a => ite t a r (bool t false)) c
    | none => unsupported t "this struct"
  | _ => unsupported t "a value of this type (only integers and structs)"

/-- The type of the flags of a value of type `ty`: a boolean, or a record of flags. -/
partial def flagTy (env : Env) : CType → Src.Ty
  | .struct id => match env.structs.lookup id with
    | some s => .record (s.fields.map fun f => (f.ty.map (flagTy env)).getD .any)
    | none => .any
  | _ => .bool

/-- The read `t` of `x.a.b`, or of `x`, where `x` is a struct local with a flag
    (`Local.flag`), with the check that `x.a.b` is set. `none` for another read. -/
def flaggedMember? (env : Env) (t : Json) : M (Option Src.LExpr) := do
  let (root, fs) ← memberPath env t
  unless kind root == "DeclRefExpr" do return none
  let some x := (refId? root).bind (List.lookup · env.locals) | return none
  let some f := x.flag | return none
  let some ty := env.typeOf? t | return none
  let c ← allSet env t (pathOf t ⟨.var f, .leaf (span root)⟩ fs) ty
  return some (checkedRead t c (pathOf t ⟨.var x.name, .leaf (span root)⟩ fs))

mutual

/-- The expression `t`, of type `int` or `unsigned int`. `env` gives the names in scope. -/
partial def expr (env : Env) (t : Json) : M Src.LExpr := do
  let some (.int ty) := env.typeOf? t | unsupported t s!"the type `{qualType t}`"
  -- a condition used as a value: `1` if it holds, else `0`
  if isCond t then return ite t (← cond env t) (int t 1) (int t 0)
  match kind t, inner t with
  | "IntegerLiteral", [] =>
    match (str t "value").bind String.toInt? with
    | some v => return int t v
    | none => unsupported t "this constant"
  -- `'a'`, an `int` in C
  | "CharacterLiteral", [] =>
    match (field t "value").bind (·.getInt?.toOption) with
    | some v => return int t v
    | none => unsupported t "this character"
  | "ParenExpr", [a] => expr env a
  | "ExprWithCleanups", [a] => expr env a
  -- the value of a `case`
  | "ConstantExpr", [a] => expr env a
  -- `e.a`, a field of the struct `e`
  | "MemberExpr", [a] =>
    if let some r ← flaggedMember? env t then return r
    let (i, _) ← member? env t
    return fieldOf t (← sexpr env a) i
  | "DeclRefExpr", [] =>
    match (refId? t).bind (List.lookup · env.locals) with
    | some l => return readLocal t l
    | none =>
      match globalRef? env t with
      | some x => return deref t x
      | none => unsupported t "this name"
  -- a conversion, implicit or written
  | "ImplicitCastExpr", [a] | "CStyleCastExpr", [a] =>
    let src := match env.typeOf? a with
      | some (.int s) => some s
      | _ => none
    match str t "castKind", src with
    | some "LValueToRValue", _ | some "NoOp", _ => expr env a
    | some "IntegralCast", some src => return convert env.checks t src ty (← expr env a)
    | _, _ => unsupported t s!"the conversion from `{qualType a}` to `{qualType t}`"
  | "BinaryOperator", [a, b] =>
    let opcode := (str t "opcode").getD ""
    if opcode == "<<" || opcode == ">>" then
      let .int k := (← expr env b).expr
        | unsupported b "a shift by an amount that isn't a constant (for now)"
      return shift env.checks t ty (opcode == "<<") (← expr env a) k
    match arith opcode with
    | some op => return arithOp env.checks t ty op (← expr env a) (← expr env b)
    | none => unsupported t s!"the operator `{opcode}`"
  | "UnaryOperator", [a] =>
    match str t "opcode" with
    | some "+" => expr env a
    | some "-" => return arithOp env.checks t ty .sub (int t 0) (← expr env a)
    -- `~a` is `-1 - a`, or `max - a` if `ty` is unsigned: it never overflows
    | some "~" =>
      let a ← expr env a
      let all := int t (if ty.signed then -1 else ty.max)
      return node t (.binop .sub all.expr a.expr) [all, a]
    | op => unsupported t s!"the operator `{op.getD ""}`"
  -- `c ? a : b`
  | "ConditionalOperator", [c, a, b] => return ite t (← cond env c) (← expr env a) (← expr env b)
  -- `a[i]`, which reads `a.(i)`: out of bounds, it is a runtime error. With flags
  -- (`Local.flag`), it is `let %i = i in let %uninit = assert %set_a.(%i) in a.(%i)`.
  | "ArraySubscriptExpr", [a, i] =>
    let some x := arrayLocal? env a | unsupported a "this array (only a local or global array)"
    let arr : Src.LExpr := ⟨.var x.name, .leaf (span a)⟩
    let i ← expr env i
    match x.flag with
    | none => return node t (.get arr.expr i.expr) [arr, i]
    | some f =>
      let idx : Src.LExpr := ⟨.var "%i", .leaf (span t)⟩
      let fl : Src.LExpr := ⟨.var f, .leaf (span a)⟩
      let read := checkedRead t (node t (.get fl.expr idx.expr) [fl, idx])
        (node t (.get arr.expr idx.expr) [arr, idx])
      return node t (.letin "%i" i.expr read.expr) [i, read]
  | "CallExpr", _ => call env t
  | k, _ => unsupported t s!"this expression ({k})"

/-- The call `t` of a function defined before it: `f(a, b)` is `f a b`, and `f()` is
    `f ()`. The arguments are computed from the first to the last (C doesn't say in which
    order). -/
partial def call (env : Env) (t : Json) : M Src.LExpr := do
  let callee :: args := inner t | unsupported t "this call"
  let some f := calleeName callee | unsupported callee "a call of this (only of a function)"
  -- `abs`, `labs` and `llabs` of `<stdlib.h>`, if the program doesn't define them:
  -- `let %abs = a in %abs < 0 ? 0 - %abs : %abs`. `0 - %abs` has the overflow check of
  -- its type, because `abs(INT_MIN)` is undefined.
  if let (false, some ty, [a]) := (env.fns.contains f, absType? f, args) then
    let v ← expr env a
    let x : Src.LExpr := ⟨.var "%abs", .leaf (span t)⟩
    let zero := int t 0
    let isNeg := node t (.binop .lt x.expr zero.expr) [x, zero]
    let body := ite t isNeg (arithOp env.checks t ty .sub zero x) x
    return node t (.letin "%abs" v.expr body.expr) [v, body]
  unless env.fns.contains f do
    unsupported callee s!"a call of `{f}`, which isn't defined in the file"
  -- an array is given by reference: the function sees its writes. Its flags come after it
  -- (`Local.flag`): all `true` for an array without flags.
  let arg (a : Json) : M (List Src.LExpr) := match arrayLocal? env a with
    | some x =>
      let v : Src.LExpr := ⟨.var x.name, .leaf (span a)⟩
      let flags : Src.LExpr := match x.flag with
        | some f => ⟨.var f, .leaf (span a)⟩
        | none =>
          let n : Src.LExpr := node a (.len v.expr) [v]
          let yes := bool a true
          node a (.alloc 0 n.expr yes.expr) [n, yes]
      pure [v, flags]
    | none => return [← value env a]
  let args ← if args.isEmpty then pure [⟨.unit, .leaf (span t)⟩] else args.flatMapM arg
  return args.foldl (fun g a => node t (.app g.expr a.expr) [g, a]) ⟨.var f, .leaf (span callee)⟩

/-- The expression `t`, whose type is a struct (`Env.structs`). -/
partial def sexpr (env : Env) (t : Json) : M Src.LExpr := do
  match kind t, inner t with
  | "ParenExpr", [a] | "ExprWithCleanups", [a] | "MaterializeTemporaryExpr", [a] => sexpr env a
  | "ImplicitCastExpr", [a] =>
    match str t "castKind" with
    | some "LValueToRValue" | some "NoOp" => sexpr env a
    | _ => unsupported t s!"the conversion from `{qualType a}` to `{qualType t}`"
  | "DeclRefExpr", [] =>
    if let some r ← flaggedMember? env t then return r
    match ((refId? t).bind (List.lookup · env.locals)).map (·.name) with
    | some x => return ⟨.var x, .leaf (span t)⟩
    | none => unsupported t "this struct (only a local or a parameter)"
  | "MemberExpr", [a] =>
    if let some r ← flaggedMember? env t then return r
    let (i, _) ← member? env t
    return fieldOf t (← sexpr env a) i
  | "CallExpr", _ => call env t
  -- `{1, 2}`: clang gives every field, in order
  | "InitListExpr", es => return struct t (← es.mapM (value env))
  | "ImplicitValueInitExpr", [] =>
    match env.typeOf? t with
    | some ty => zeroOf env t ty
    | none => unsupported t s!"the type `{qualType t}`"
  | "ConditionalOperator", [c, a, b] => return ite t (← cond env c) (← sexpr env a) (← sexpr env b)
  | k, _ => unsupported t s!"this expression ({k})"

/-- The expression `t`: a struct (`sexpr`) or an integer (`expr`). -/
partial def value (env : Env) (t : Json) : M Src.LExpr :=
  if let some (.struct _) := env.typeOf? t then sexpr env t else expr env t

/-- The condition `t` as a boolean: a comparison, `&&` and `||` (which compute their right
    side only if they need it), `!`, or an `int` that holds if it isn't `0`. -/
partial def cond (env : Env) (t : Json) : M Src.LExpr := do
  match kind t, str t "opcode", inner t with
  | "ParenExpr", _, [a] => cond env a
  | "BinaryOperator", some "&&", [a, b] => return ite t (← cond env a) (← cond env b) (bool t false)
  | "BinaryOperator", some "||", [a, b] => return ite t (← cond env a) (bool t true) (← cond env b)
  | "UnaryOperator", some "!", [a] => return ite t (← cond env a) (bool t false) (bool t true)
  | "BinaryOperator", some op, [a, b] =>
    match cmp op with
    | some op =>
      let a ← expr env a
      let b ← expr env b
      return node t (.binop op a.expr b.expr) [a, b]
    | none => ne0 t
  | _, _, _ => ne0 t
where
  /-- `t != 0`. -/
  ne0 (t : Json) : M Src.LExpr := do
    let a ← expr env t
    let zero := int t 0
    return node t (.binop .ne a.expr zero.expr) [a, zero]

end

/-! ## Statements

A statement is translated with the code that comes after it, its continuation `k`
(continuation-passing style): `int x = e; rest` is `let x = e in rest`. Each local of a
function has its own name in the core language, so a local that hides another one in a
block gets another name, and the code after the block sees the first one again. An
assignment `x = e;` binds the name of `x` again: `let x = e in rest`. `return e;` gives
`e`, without its continuation. An `if` without jumps gives the new values of the locals
(`ifValues`). After an `if` with a jump, the continuation is a function `%join` of the
locals, called at the end of each branch (a join point, `joinMark`). A loop is a
recursive function `%loop` of the locals that it may assign. It ends by calling the join
point of the code after it. -/

/-- The start of the names of the join points (`join`): `%join`, `%join%2`, ... -/
def joinMark : String := "%join"

/-- What the translation of statements records. -/
structure Names where
  /-- The names used so far. -/
  used : List String := []
  /-- The invariants of the loops so far, by the name of the function `%loop` of each loop. -/
  invariants : List (String × List Src.Term) := []
  /-- The bytes of the annotations used so far as loop invariants. -/
  annotsUsed : List Nat := []
  /-- The types of the parameters of the loops so far, by the name of the function `%loop`
      of each loop. -/
  loopTypes : List (String × List Src.Ty) := []
  /-- The names of the join points so far (`join`). -/
  joins : List String := []
  /-- The loops so far that have no `loop invariant`: the byte where each one starts. -/
  bareLoops : List Nat := []

/-- The translation of statements, which also gives each local of the function its own
    name. -/
abbrev S := StateT Names M

/-- A name for the local `x` that the function doesn't use yet: `x`, else `x%2`, ... -/
def fresh (x : String) : S String := do
  let used := (← get).used
  let t := (used.filter fun u => u == x || u.startsWith (x ++ "%")).length
  let y := if t == 0 then x else s!"{x}%{t + 1}"
  modify fun st => { st with used := y :: used }
  return y

/-- The name of C of the local `y` of the core language: `x` for `x%2` (`fresh`). -/
def cName (y : String) : String :=
  (y.splitOn "%").headD y

/-- The invariants of the annotation just before the loop `s`, if there is one, recorded
    for the function `ln` of the loop. They are checked with the types of the locals in
    scope (`Acsl.check`), so they may read the fields of a struct. Their names of C become
    the names of the locals in the core language. They may also name the global variables.
    Without an annotation, the start of `s` is recorded in `bareLoops`. -/
def invariantsOf (env : Env) (s : Json) (ln : String) : S Unit := do
  let some a := env.annots.find? (·.next == (span s).start)
    | modify fun st => { st with bareLoops := st.bareLoops ++ [(span s).start] }
  let off := a.start
  -- the type of each name of C: the type of the innermost local of that name
  let T : Acsl.Types CType := {
    name? := fun x => (env.locals.find? (cName ·.2.name == x)).map (·.2.ty),
    fields? := env.fields?, text := env.typeText }
  let mut ts ← a.invariants.mapM fun t => match Acsl.check T off t with
    | .ok t => pure t
    | .error (p, msg) => throw (⟨p, p⟩, s!"the loop invariant can't be read: {msg}")
  -- each name of C, as the innermost local of that name
  for x in (ts.flatMap Term.vars).eraseDups do
    match env.locals.find? (cName ·.2.name == x) with
    | some (_, y) => ts := ts.map (Acsl.rename x y.name)
    | none =>
      -- a global variable keeps its name
      if env.refs.any (·.2 == x) then continue
      throw (⟨off, off⟩, s!"the loop invariant uses `{x}`, which isn't a local here")
  modify fun st => { st with invariants := st.invariants ++ [(ln, ts)],
                             annotsUsed := off :: st.annotsUsed }

/-- `let x = e in rest`, with the positions of `t`. -/
def letin (t : Json) (x : String) (e rest : Src.LExpr) : Src.LExpr :=
  node t (.letin x e.expr rest.expr) [e, rest]

/-- The local that `t` refers to (`DeclRefExpr`), with the id of its declaration, and with
    the casts of clang around it. -/
partial def local? (env : Env) (t : Json) : Option (DeclId × Local) :=
  match kind t, inner t with
  | "DeclRefExpr", [] => (refId? t).bind fun id => (env.locals.lookup id).map (id, ·)
  | "ParenExpr", [a] => local? env a
  | _, _ => none

/-- The expression statement `t`: an assignment (`l = e`, `l += e`, `l++`, `--l`, ...),
    or an expression whose value is dropped. `l` is a local, a global variable, or an element
    `a[i]` of an array. -/
def exprStmt (env : Env) (t : Json) (k : Env → S Src.LExpr) : S Src.LExpr := do
  let typeOf (ty : String) : S IntType := do
    let some (.int it) := env.cType? ty | unsupported t s!"the type `{ty}`"
    return it
  -- `l = f v`, where `v` is the value of `l` before. For a local `x`, it is
  -- `let x = f x in ...`. For a global variable `x`, it is `x := f !x; ...`. For `a[i]`, it
  -- is `let %i = i in a.(%i) <- f a.(%i); ...`: `i` is computed once. With flags
  -- (`Local.flag`), `a.(%i)` is read with the check that it is set, and `%set_a.(%i)` becomes
  -- `true`.
  -- `x.a.b = v` gives `x` a new struct
  let assign (l : Json) (f : Src.LExpr → Src.LExpr) : S Src.LExpr := do
    let lhs := l
    let (l, fs) ← memberPath env l
    if let some (id, x) := local? env l then
      let xv : Src.LExpr := ⟨.var x.name, .leaf (span t)⟩
      match x.flag, env.typeOf? lhs with
      | some flag, some ty =>
        let fv : Src.LExpr := ⟨.var flag, .leaf (span l)⟩
        -- the value before, read with the check that it is set
        let c ← allSet env lhs (pathOf lhs fv fs) ty
        let v := setPath t (fun old => f (checkedRead lhs c old)) fs xv
        -- `x.a.b` has a value from here on: its flags are `true`
        let set ← flagsOf env t true ty
        let flags := setPath t (fun _ => set) fs fv
        -- after `x = e`, all of `x` is set: the reads after this don't check it
        let env' := if !fs.isEmpty then env else
          { env with locals := env.locals.map fun (i, y) =>
              if i == id then (i, { y with flag := none }) else (i, y) }
        return letin t x.name v (letin t flag flags (← k env'))
      | _, _ => return letin t x.name (setPath t f fs xv) (← k env)
    let f := setPath t f fs
    if let some x := globalRef? env l then
      let r : Src.LExpr := ⟨.var x, .leaf (span l)⟩
      let v := f (deref l x)
      return letin t "_" (node t (.assign r.expr v.expr) [r, v]) (← k env)
    match kind l, inner l with
    | "ArraySubscriptExpr", [a, i] =>
      let some y := arrayLocal? env a | unsupported a "this array (only a local or global array)"
      let arr : Src.LExpr := ⟨.var y.name, .leaf (span a)⟩
      let idx : Src.LExpr := ⟨.var "%i", .leaf (span i)⟩
      let old := node l (.get arr.expr idx.expr) [arr, idx]
      let rest ← k env
      match y.flag with
      | none =>
        let write := node t (.set arr.expr idx.expr (f old).expr) [arr, idx, f old]
        return letin t "%i" (← expr env i) (letin t "_" write rest)
      | some fl =>
        let fv : Src.LExpr := ⟨.var fl, .leaf (span a)⟩
        let v := f (checkedRead l (node l (.get fv.expr idx.expr) [fv, idx]) old)
        let write := node t (.set arr.expr idx.expr v.expr) [arr, idx, v]
        let yes := bool t true
        let setFlag := node t (.set fv.expr idx.expr yes.expr) [fv, idx, yes]
        return letin t "%i" (← expr env i) (letin t "_" write (letin t "_" setFlag rest))
    | _, _ => unsupported l "an assignment to this"
  if let some c := assertCond? t then
    let c ← cond env c
    return letin t "_" (node t (.assert c.expr) [c]) (← k env)
  match kind t, str t "opcode", inner t with
  | "BinaryOperator", some "=", [l, r] =>
    let r ← value env r
    assign l fun _ => r
  -- `l op= r` computes in the type `computeResultType`
  | "CompoundAssignOperator", some op, [l, r] =>
    let lt ← typeOf (qualType l)
    let ct ← typeOf (((field t "computeResultType").bind (str · "qualType")).getD "")
    if op == "<<=" || op == ">>=" then
      let .int k := (← expr env r).expr
        | unsupported r "a shift by an amount that isn't a constant (for now)"
      return ← assign l fun v =>
        convert env.checks t ct lt (shift env.checks t ct (op == "<<=") (convert env.checks t lt ct v) k)
    let some o := arith (String.ofList (op.toList.dropLast)) | unsupported t s!"the operator `{op}`"
    let r ← expr env r
    assign l fun v =>
      convert env.checks t ct lt (arithOp env.checks t ct o (convert env.checks t lt ct v) r)
  | "UnaryOperator", some op, [l] =>
    if op == "++" || op == "--" then
      let o := if op == "++" then BinOp.add else .sub
      let lt ← typeOf (qualType l)
      assign l fun v => arithOp env.checks t lt o v (int t 1)
    else return letin t "_" (← expr env t) (← k env)
  | "CallExpr", _, _ => return letin t "_" (← call env t) (← k env)
  | _, _, _ => return letin t "_" (← expr env t) (← k env)

/-- The values of the list `l`, such as `{1, 2}` in `int a[3] = {1, 2};`. If the list has
    fewer values than the array has elements, clang puts the values in `array_filler`,
    after the value of the other elements (`ImplicitValueInitExpr`, which is `0`). -/
def initList (env : Env) (l : Json) : M (List Src.LExpr) :=
  match field l "array_filler" with
  | some (.arr a) =>
    match a.toList with
    | f :: es =>
      if kind f == "ImplicitValueInitExpr" then es.mapM (expr env)
      else unsupported f "this value of the other elements"
    | [] => pure []
  | _ => (inner l).mapM (expr env)

/-- `let y = Array.make n 0 in ... rest`, for the array `int a[n] = {1, 2}` declared by `d`:
    the first elements of `y` are those of `{1, 2}`. -/
def array (env : Env) (d : Json) (y : String) (n : Nat) (rest : Src.LExpr) : M Src.LExpr := do
  let elems ← match inner d with
    | [l] => if kind l == "InitListExpr" then initList env l
             else unsupported l "this value of an array"
    | _ => pure []
  -- `y.(j) <- e`, for the `j`-th element `e` of the list
  let arr : Src.LExpr := ⟨.var y, .leaf (span d)⟩
  let writes := elems.zipIdx.foldr (fun (e, j) r =>
    let jl := int d j
    letin d "_" (node d (.set arr.expr jl.expr e.expr) [arr, jl, e]) r) rest
  let n := int d n
  let zero := int d 0
  return letin d y (node d (.alloc 0 n.expr zero.expr) [n, zero]) writes

/-- The locals declared by `ds` (`int x = e, y;`, `int a[3] = {1, 2};`), then `k`. An `int`
    local, struct or array without a value has flags (`Local.flag`): reading it before it is set
    fails, as it is undefined behaviour in C. An array `int a[n]` is `Array.make n 0`, and its
    first elements are those of `{1, 2}`. -/
def decls (env : Env) (ds : List Json) (k : Env → S Src.LExpr) : S Src.LExpr := do
  match ds with
  | [] => k env
  | d :: ds =>
    unless kind d == "VarDecl" do unsupported d "this declaration"
    let some id := declId? d | unsupported d "a declaration without an id"
    let some x := str d "name" | unsupported d "a declaration without a name"
    let y ← fresh x
    match env.typeOf? d with
    | some (.array (some n)) =>
      if (inner d).isEmpty then
        -- no value: the flags `%set_a` of the elements are `false` until they are set
        let flag ← fresh ("%set_" ++ y)
        let env' := { env with locals := (id, ⟨y, .array (some n), some flag⟩) :: env.locals }
        let len := int d n
        let no := bool d false
        let flags := node d (.alloc 0 len.expr no.expr) [len, no]
        return letin d flag flags (← array env d y n (← decls env' ds k))
      let env' := { env with locals := (id, { name := y, ty := .array (some n) }) :: env.locals }
      array env d y n (← decls env' ds k)
    -- a struct: the value of the declaration, or zeros with the flags `false`
    | some (.struct s) =>
      match inner d with
      | [e] =>
        let rest ← decls { env with locals := (id, { name := y, ty := .struct s }) :: env.locals } ds k
        return letin d y (← sexpr env e) rest
      | _ =>
        let flag ← fresh ("%set_" ++ y)
        let rest ← decls { env with locals := (id, ⟨y, .struct s, some flag⟩) :: env.locals } ds k
        return letin d flag (← flagsOf env d false (.struct s)) (letin d y (← zeroOf env d (.struct s)) rest)
    | some (.int ty) =>
      match inner d with
      | [e] =>
        let rest ← decls { env with locals := (id, ⟨y, .int ty, none⟩) :: env.locals } ds k
        return letin d y (← expr env e) rest
      -- no value: `x` is `0`, and its flag `%set_x` is `false` until `x` is set
      | _ =>
        let flag ← fresh ("%set_" ++ y)
        let rest ← decls { env with locals := (id, ⟨y, .int ty, some flag⟩) :: env.locals } ds k
        return letin d flag (bool d false) (letin d y (int d 0) rest)
    | _ => unsupported d s!"the type `{qualType d}`"

/-- The ids of the locals that `t` assigns: `x = e`, `x += e`, `x++`, ... -/
partial def assigned (t : Json) : List DeclId :=
  let here := match kind t, str t "opcode", inner t with
    | "BinaryOperator", some "=", l :: _ | "CompoundAssignOperator", _, l :: _ => declId l
    | "UnaryOperator", some op, [l] => if op == "++" || op == "--" then declId l else []
    | _, _, _ => []
  here ++ (inner t).flatMap assigned
where
  /-- The id of the declaration that `t` refers to. -/
  declId (t : Json) : List DeclId :=
    match kind t, inner t with
    | "DeclRefExpr", _ => (refId? t).toList
    | "ParenExpr", [a] => declId a
    | "MemberExpr", [a] => declId a
    | _, _ => []

/-- The statement `t` has a `return`, a `break` or a `continue`. -/
partial def hasJump (t : Json) : Bool :=
  ["ReturnStmt", "BreakStmt", "ContinueStmt"].contains (kind t) || (inner t).any hasJump

/-- Every path of the statement `t` ends with a `return`, a `break` or a `continue`. So the
    code after `t` never runs after `t`. -/
partial def alwaysJumps (t : Json) : Bool :=
  match kind t, inner t with
  | "ReturnStmt", _ | "BreakStmt", _ | "ContinueStmt", _ => true
  | "CompoundStmt", ss => ss.any alwaysJumps
  | "IfStmt", [_, a, b] => alwaysJumps a && alwaysJumps b
  | _, _ => false

/-- The application of `f` to `args`, with the positions of `t`. -/
def apps (t : Json) (f : Src.LExpr) (args : List Src.LExpr) : Src.LExpr :=
  args.foldl (fun f a => node t (.app f.expr a.expr) [f, a]) f

/-- The join point of the code `rest` after the statement `t`: the function
    `fun x -> fun y -> rest` of the names `xs` of the locals that `t` may change (`fun _`
    without any), and its call `%join x y` (or `%join ()`), which ends each branch of `t`.
    Gives the name `%join`, the function and the call. -/
def join (t : Json) (xs : List String) (rest : Src.LExpr) : S (String × Src.LExpr × Src.LExpr) := do
  let k ← fresh joinMark
  modify fun st => { st with joins := st.joins ++ [k] }
  let ps := if xs.isEmpty then ["_"] else xs
  let fn := ps.foldr (fun x b => node t (.lam x b.expr) [b]) rest
  -- the call isn't in the file, so it has no span
  let sp := Span.prelude
  let var (x : String) : Src.LExpr := ⟨.var x, .leaf sp⟩
  let args := if xs.isEmpty then [⟨.unit, .leaf sp⟩] else xs.map var
  let call := args.foldl (fun f a => ⟨.app f.expr a.expr, .node sp [f.loc, a.loc]⟩) (var k)
  return (k, fn, call)

/-- A recursive function `%loop` of the locals `xs` and of their flags, and its call `%loop x y`. The types of
    its parameters are recorded. -/
def recCall (env : Env) (t : Json) (ls : List Local) : S (String × Src.LExpr) := do
  let ln ← fresh "%loop"
  -- a flag (`Local.flag`) is a boolean, or a record of them for a struct
  let tys := if ls.isEmpty then [Ty.unit] else ls.flatMap fun l =>
    let ty := match l.ty with
      | .array _ => .machine .int32
      | ty => (valueTy env ty).getD .any
    ty :: l.flag.toList.map fun _ => flagTy env l.ty
  let xs := Local.names ls
  modify fun st => { st with loopTypes := st.loopTypes ++ [(ln, tys)] }
  let var (x : String) : Src.LExpr := ⟨.var x, .leaf (span t)⟩
  let args := if xs.isEmpty then [⟨.unit, .leaf (span t)⟩] else xs.map var
  return (ln, apps t (var ln) args)

/-- `let rec f x = fun y -> body in call`, for the names `xs` (`x`, `y`, ...). -/
def recFn (t : Json) (f : String) (xs : List String) (body call : Src.LExpr) : Src.LExpr :=
  let (x, ys) := match xs with
    | x :: ys => (x, ys)
    | [] => ("_", [])
  let b := ys.foldr (fun y b => node t (.lam y b.expr) [b]) body
  node t (.letrec f x b.expr call.expr) [b, call]

/-- A part of the body of a `switch`: a label `case v` (`some v`) or `default` (`none`),
    or a statement. -/
inductive SwitchPart where
  | label (v : Option Json)
  | stmt (s : Json)

/-- The parts of the statement `s` of the body of a `switch`. clang puts the statement
    after a label inside it: `case 2: case 3: x = 1;` is two labels, then a statement. -/
partial def switchParts (s : Json) : List SwitchPart :=
  match kind s, inner s with
  | "CaseStmt", [v, b] => .label (some v) :: switchParts b
  | "DefaultStmt", [b] => .label none :: switchParts b
  | _, _ => [.stmt s]

/-- The cases of a `switch`, from its parts: the labels of each case, and its statements.
    Labels in a row make one case. -/
def switchCases (parts : List SwitchPart) : List (List (Option Json) × List Json) :=
  parts.foldl (init := []) fun cs p =>
    match p, cs.getLast? with
    | .label v, some (ls, []) => cs.dropLast ++ [(ls ++ [v], [])]
    | .label v, _ => cs ++ [([v], [])]
    | .stmt t, some (ls, ss) => cs.dropLast ++ [(ls, ss ++ [t])]
    | .stmt _, none => cs

/-- Where `break` and `continue` go in the innermost loop: the call of the code after the
    loop, and the code that starts the next iteration. -/
structure Jumps where
  brk : Src.LExpr
  cont : Src.LExpr

mutual

/-- The statement `s`, then `k` with the names in scope after `s`. `jumps` are those of the
    innermost loop around `s`, if there is one. -/
partial def stmt (jumps : Option Jumps) (env : Env) (s : Json) (k : Env → S Src.LExpr) :
    S Src.LExpr := do
  match kind s, inner s with
  -- the locals of a block are only in scope in the block
  | "CompoundStmt", ss => stmts jumps env ss fun _ => k env
  | "DeclStmt", ds => decls env ds k
  -- the code after `return`, `break` and `continue` never runs. It is translated anyway,
  -- and dropped, so that code that isn't supported there is rejected too.
  | "ReturnStmt", [e] => do let _ ← k env; value env e
  | "ReturnStmt", [] => do let _ ← k env; return ⟨.unit, .leaf (span s)⟩
  -- `if`: both branches end with the call of the join point of the code after the `if`
  | "IfStmt", c :: t :: e =>
    let xs := env.locals.filter (fun (id, _) => (assigned s).contains id) |>.map (·.2) |> Local.names
    if !hasJump s then ifValues env s c t e.head? xs k else
    -- A branch that always jumps never reaches the code after the `if`. If only one branch
    -- reaches that code, the code goes at the end of that branch, without a join point.
    -- The branch that jumps gets `()` as its continuation, and drops it.
    let tJumps := alwaysJumps t
    let eJumps := match e with
      | [e] => alwaysJumps e
      | _ => false
    if tJumps || eJumps then
      let dropped : Env → S Src.LExpr := fun _ => pure ⟨.unit, .leaf (span s)⟩
      -- if both branches jump, the code after the `if` is translated anyway, and dropped,
      -- so that code that isn't supported there is rejected too
      if tJumps && eJumps then
        let _ ← k env
      let c ← cond env c
      let t ← stmt jumps env t (if tJumps then dropped else k)
      let e ← match e with
        | [e] => stmt jumps env e (if eJumps then dropped else k)
        | _ => k env
      return ite s c t e
    else
    let (kn, fn, call) ← join s xs (← k env)
    let c ← cond env c
    let t ← stmt jumps env t fun _ => pure call
    let e ← match e with
      | [e] => stmt jumps env e fun _ => pure call
      | _ => pure call
    return letin s kn fn (ite s c t e)
  | "WhileStmt", [c, b] => loop s env (some c) b none k
  -- `for (init; c; inc) b`: the locals of `init` are only in scope in the loop
  | "ForStmt", [init, _, c, inc, b] =>
    let c := if kind c == "" then none else some c
    let inc := if kind inc == "" then none else some inc
    if kind init == "" then loop s env c b inc k
    else stmt jumps env init fun env' => loop s env' c b inc fun _ => k env
  | "DoStmt", [b, c] => doLoop s env b c k
  | "SwitchStmt", [c, b] => switchStmt jumps env s c b k
  | "BreakStmt", _ =>
    match jumps with
    | some j => do let _ ← k env; return j.brk
    | none => unsupported s "`break` outside a loop"
  | "ContinueStmt", _ =>
    match jumps with
    | some j => do let _ ← k env; return j.cont
    | none => unsupported s "`continue` outside a loop"
  | "NullStmt", _ => k env
  | k', _ =>
    if k'.endsWith "Stmt" then unsupported s s!"this statement ({k'})"
    else exprStmt env s k

/-- The `if` `s` without jumps, then `k`, without join point. Each local `x` of `xs` gets
    the value of an `if`: `let x' = (if c then (t; x) else (e; x)) in let x = x' in k`. -/
partial def ifValues (env : Env) (s c t : Json) (e : Option Json) (xs : List String)
    (k : Env → S Src.LExpr) : S Src.LExpr := do
  let c ← cond env c
  -- the value of `x` after the branch `b` (`()` without `x`), or before, without `else`
  let after (b : Option Json) (x : Option String) : S Src.LExpr :=
    let v : Src.LExpr := ⟨(x.map Expr.var).getD .unit, .leaf (span s)⟩
    match b with
    | some b => stmt none env b fun _ => pure v
    | none => pure v
  let targets := if xs.isEmpty then [none] else xs.map some
  -- the new values, in fresh names, so that each `if` sees the values before them
  let mut vals : List (String × Src.LExpr) := []
  for x in targets do
    let tmp ← fresh ((x.getD "_") ++ "%if")
    vals := vals ++ [(tmp, ite s c (← after (some t) x) (← after e x))]
  -- then each local gets its new value
  let rest := (xs.zip vals).foldr (fun (x, (tmp, _)) r =>
    letin s x ⟨.var tmp, .leaf (span s)⟩ r) (← k env)
  return vals.foldr (fun (tmp, v) r => letin s tmp v r) rest

/-- The loop `s`, `while (c) b`, with `inc` after `b` for a `for`: the recursive function
    `%loop` of the locals `xs` that the loop may assign,
    `let rec %loop x = fun y -> if c then [b; inc; %loop x y] else %join x y in %loop x y`,
    where `%join` is the join point of the code after the loop (`join`). Without `c`, the
    condition holds. `break` is `%join x y`, and `continue` is `inc; %loop x y`. -/
partial def loop (s : Json) (env : Env) (c : Option Json) (b : Json) (inc : Option Json)
    (k : Env → S Src.LExpr) : S Src.LExpr := do
  let ls := env.locals.filter (fun (id, _) => (assigned s).contains id) |>.map (·.2)
  let xs := Local.names ls
  let (kn, kfn, exit) ← join s xs (← k env)
  let (ln, again) ← recCall env s ls
  invariantsOf env s ln
  let c ← match c with
    | some c => cond env c
    | none => pure (bool s true)
  let next ← match inc with
    | some i => exprStmt env i fun _ => pure again
    | none => pure again
  let body ← stmt (some ⟨exit, next⟩) env b fun _ => pure next
  return letin s kn kfn (recFn s ln xs (ite s c body exit) again)

/-- The loop `do b while (c)`: as `loop`, with the test of `c` after `b`. `continue` goes
    to the test. -/
partial def doLoop (s : Json) (env : Env) (b c : Json) (k : Env → S Src.LExpr) : S Src.LExpr := do
  let ls := env.locals.filter (fun (id, _) => (assigned s).contains id) |>.map (·.2)
  let xs := Local.names ls
  let (kn, kfn, exit) ← join s xs (← k env)
  let (ln, again) ← recCall env s ls
  invariantsOf env s ln
  let test :=ite s (← cond env c) again exit
  let body ← stmt (some ⟨exit, test⟩) env b fun _ => pure test
  return letin s kn kfn (recFn s ln xs body again)

/-- `switch (c) b`, then `k`: a chain of `if`s on `%switch = c`, with `default` last.
    `break` goes to the code after the `switch`. A case that doesn't end with a jump goes on
    with the statements of the next case: they are copied after its own. -/
partial def switchStmt (jumps : Option Jumps) (env : Env) (s c b : Json)
    (k : Env → S Src.LExpr) : S Src.LExpr := do
  let parts := (if kind b == "CompoundStmt" then inner b else [b]).flatMap switchParts
  if let some (.stmt t) := parts.head? then
    unsupported t "a statement before the first `case` of a `switch`"
  let cases := (switchCases parts).foldr (init := []) fun (ls, ss) after =>
    match after, ss.getLast? with
    | (_, next) :: _, some last => if alwaysJumps last then (ls, ss) :: after else (ls, ss ++ next) :: after
    | (_, next) :: _, none => (ls, next) :: after
    | [], _ => [(ls, ss)]
  let xs := env.locals.filter (fun (id, _) => (assigned s).contains id) |>.map (·.2) |> Local.names
  let (kn, fn, call) ← join s xs (← k env)
  let tag ← fresh "%switch"
  let tagVar : Src.LExpr := ⟨.var tag, .leaf (span c)⟩
  -- clang rejects `continue` outside a loop, so `()` is never used
  let cont := (jumps.map (·.cont)).getD ⟨.unit, .leaf (span s)⟩
  let caseJumps : Jumps := ⟨call, cont⟩
  -- the code of each case, in the order of the file
  let bodies ← cases.mapM fun (ls, ss) => do
    return (ls, ← stmts (some caseJumps) env ss fun _ => pure call)
  -- the `default` case. Without it, the code after the `switch`.
  let dflt := ((bodies.find? (·.1.any Option.isNone)).map (·.2)).getD call
  -- `%switch = 2 || %switch = 3`
  let test (ls : List Json) : S Src.LExpr := do
    let tests ← ls.mapM fun v => do
      let e ← expr env v
      return node v (.binop .eq tagVar.expr e.expr) [tagVar, e]
    match tests.reverse with
    | [] => return bool s false
    | t :: ts => return ts.foldl (fun r a => ite s a (bool s true) r) t
  let chain ← bodies.foldrM (init := dflt) fun (ls, body) rest => do
    if ls.any Option.isNone then return rest
    return ite s (← test (ls.filterMap id)) body rest
  return letin s kn fn (letin c tag (← expr env c) chain)

/-- The statements `ss`, one after the other, then `k`. -/
partial def stmts (jumps : Option Jumps) (env : Env) (ss : List Json) (k : Env → S Src.LExpr) :
    S Src.LExpr :=
  match ss with
  | [] => k env
  | s :: ss => stmt jumps env s fun env => stmts jumps env ss k

end

/-- The body `t` of the function `f`. If it ends without `return`, `main` gives `0`, as
    in C, and a function that returns `void` gives `()`. In the other functions, the end
    is the check `let %noReturn = assert false in ()`, at the `}`: their result would be
    undefined. `names` are the names of the parameters, and of the loops of the functions
    before `f`: each loop of the file gets its own name. Also gives what the
    translation recorded. -/
def body (f : String) (isVoid : Bool) (env : Env) (names : List String) (t : Json) :
    M (Src.LExpr × Names) :=
  let sp := endSpan t
  let g := Loc.leaf sp
  let fallOff : Src.LExpr :=
    if f == "main" then int t 0
    else if isVoid then ⟨.unit, .leaf (span t)⟩
    else ⟨.letin Var.noReturn.name (.assert (.bool false)) .unit, .node sp [.node sp [g], g]⟩
  (stmt none env t fun _ => pure fallOff).run { used := names }

/-- A part of the text before a declaration, for `contractBefore`. -/
inductive BeforeDecl where
  /-- An ACSL annotation from the byte `start` to the byte `stop`: `/*@ ... */`, or a
      line `//@ ...` (`line`). -/
  | annot (start stop : Nat) (line : Bool)
  /-- Code at the byte `at_`. -/
  | code (at_ : Nat)

open ParseIt ParseIt.Char in
/-- One part of a text that starts at the byte `lo` of the file. A space, an ordinary
    comment or a `#` line gives `none`. -/
def beforeDeclPart (lo : Nat) : P (Option BeforeDecl) := do
  let s := lo + (← pos)
  let str (t : String) : P Unit := ParseIt.Char.string t *> pure ()
  let toLineEnd : P Unit := dropMany (tokenFilter (· != '\n')) *> pure ()
  let toCommentEnd : P Unit := dropUntil (str "*/") anyToken *> pure ()
  let annot (line : Bool) : P (Option BeforeDecl) := do
    return some (.annot s (lo + (← pos)) line)
  (do str "/*@"; toCommentEnd; annot false) <|>
  (do str "/*"; toCommentEnd; return none) <|>
  (do str "//@"; toLineEnd; annot true) <|>
  (do str "//"; toLineEnd; return none) <|>
  (do str "#"; toLineEnd; return none) <|>
  (do let _ ← ASCII.whitespace; return none) <|>
  (do let _ ← anyToken; return some (.code s))

open ParseIt ParseIt.Char in
/-- The annotations and the code in `text`, which starts at the byte `lo` of the file. -/
def beforeDeclParts (text : String) (lo : Nat) : List BeforeDecl :=
  let p : P (Array (Option BeforeDecl)) := takeMany (beforeDeclPart lo) <* endOfInput
  match p.parseString text with
  | .ok parts => parts.toList.filterMap id
  | .error _ => []

/-- The text of the annotation from the byte `s` to the byte `e` of `src`. `line` says
    that it is made of `//@` lines: they are given as one `/*@ ... */`. -/
def annotText (src : String) (s e : Nat) (line : Bool) : String :=
  let text := (String.fromUTF8? (src.toUTF8.extract s e)).getD ""
  -- `//@ a` and `//@ b` on the next line: `/*@ a` and `    b`, then `*/`
  if line then "/*@" ++ (text.drop 3).toString.replace "//@" "   " ++ " */" else text

/-- The contract just before a declaration, in the bytes `lo` to `hi` of `src`: its offset
    and its text. Clang drops comments, so the text is read again (TODO: its possible to
    ask clang to keep comments, investiage if it would be better). The contract is one
    `/*@ ... */`, or `//@` lines in a row, given as one `/*@ ... */`. Ordinary comments and
    `#` lines may follow it. Two contracts, or code after the contract, are errors, so that
    no contract is ignored. -/
def contractBefore (src : String) (lo hi : Nat) : M (Option (Nat × String)) := do
  let before := (String.fromUTF8? (src.toUTF8.extract lo hi)).getD ""
  let parts : List BeforeDecl := beforeDeclParts before lo
  -- the `//@` lines one after the other form one annotation
  let annots : List BeforeDecl := parts.foldr (init := []) fun p acc =>
    match p, acc with
    | .annot s _ true, .annot _ e true :: rest => .annot s e true :: rest
    | .annot .., _ => p :: acc
    | .code _, _ => acc
  match annots with
  | [] => return none
  | [.annot s e line] =>
    if let some (.code c) := parts.find? fun | .code c => c > s | _ => false then
      throw (⟨c, c⟩, "a contract must come just before its function")
    return some (s, annotText src s e line)
  | _ :: .annot s _ _ :: _ => throw (⟨s, s⟩, "a function has only one contract")
  | _ => return none

/-- The annotations in the body `t` of a function, read as `loop invariant`s. `//@` lines
    in a row form one annotation. An annotation that can't be read is an error. -/
def loopAnnots (src : String) (t : Json) : M (List Annot) := do
  let sp := span t
  let text := (String.fromUTF8? (src.toUTF8.extract sp.start sp.stop)).getD ""
  -- the `//@` lines in a row, without code between them, form one annotation
  let parts : List BeforeDecl := (beforeDeclParts text sp.start).foldr (init := []) fun p acc =>
    match p, acc with
    | .annot s _ true, .annot _ e true :: rest => .annot s e true :: rest
    | _, _ => p :: acc
  let rec go : List BeforeDecl → M (List Annot)
    | .annot s e line :: rest => do
      let some (.code c) := rest.find? (fun | .code _ => true | _ => false)
        | throw (⟨s, s⟩, "an annotation in a function must be a `loop invariant`, just before its loop")
      match Acsl.parseInvariants (annotText src s e line) s with
      | .ok ts => return { next := c, start := s, invariants := ts } :: (← go rest)
      | .error (p, msg) => throw (⟨p, p⟩, s!"the loop invariant can't be read: {msg}")
    | _ :: rest => go rest
    | [] => return []
  go parts

/-- The names of the functions that `e` calls. -/
partial def calls : Src.Expr → List String
  | .app (.var f) a => f :: calls a
  | e => (Expr.kids e).flatMap calls

/-- The function body `t` is `{ assert(0); }`, up to spaces, in the file text `src`. Such
    a function is a stub: `diva synth` asks an LLM for its body. -/
def isStub (src : String) (t : Json) : Bool :=
  let sp := span t
  let text := String.Pos.Raw.extract src ⟨sp.start⟩ ⟨sp.stop⟩
  String.ofList (text.toList.filter (!·.isWhitespace)) == "{assert(0);}"

/-- The type of a parameter: for the local, for `prove` and for `analyze --entry`.
    A parameter `int a[]` or `int *a` is an array of `int`s, which the caller gives. -/
def paramType (env : Env) (ty : CType) : Option (CType × Src.Ty) :=
  match ty with
  | .array none => some (ty, .any)
  | .int t => some (ty, .machine t)
  | .struct _ => (valueTy env ty).map (ty, ·)
  | _ => none

/-- The C function `t` as `let f = fun x -> ... -> body` (`fun _` without parameters),
    with its parameter types keyed by the span of their `fun`. A stub (`isStub`) becomes
    `assert false`. `contract`: the contract and its offset (`contractBefore`). `loops`:
    the loop names used so far, returned with those of `t`, so each loop name is unique. -/
def function (src : String) (contract : Option (Nat × String)) (fns : List String)
    (globals : Env) (loops : List String) (t : Json) :
    M (String × Src.Item × Loc × List TypeHint × Src.LExpr × List String) := do
  let some f := str t "name" | unsupported t "a function without a name"
  -- the type of a function is `int (int, int)`: its result type comes first
  let resultType := globals.cType? (((qualType t).splitOn " (").headD "")
  let result : Src.Ty ← match resultType with
    | some .void => pure .unit
    | some ty => match valueTy globals ty with
      | some ty => pure ty
      | none => unsupported t s!"the type `{qualType t}` (only functions that return `void`, an integer or a struct)"
    | none => unsupported t s!"the type `{qualType t}` (only functions that return `void`, an integer or a struct)"
  let params := (inner t).filter (kind · == "ParmVarDecl")
  let params ← params.mapM fun p => do
    let some ty := (globals.typeOf? p).bind (paramType globals) | unsupported p s!"the type `{qualType p}`"
    let some id := declId? p | unsupported p "a parameter without an id"
    let some x := str p "name" | unsupported p "a parameter without a name"
    return (id, x, ty)
  -- an array parameter has flags (`Local.flag`): a hidden parameter `%set_a` after it
  let flagOf (x : String) (ty : CType) : Option String :=
    if let .array _ := ty then some ("%set_" ++ x) else none
  let locals := params.map fun (id, x, (ty, _)) => (id, ({ name := x, ty, flag := flagOf x ty } : Local))
  let types := params.flatMap fun (_, x, (cty, ty)) =>
    (x, ty) :: ((flagOf x cty).map fun f => (f, (.any : Src.Ty))).toList
  let some b := (inner t).getLast? | unsupported t "a function without a body"
  let names := types.map (·.1)
  -- `main` is the program, not a function: nothing gives it arguments
  if f == "main" && !names.isEmpty then
    unsupported t "`main` with parameters (the program is the body of `main`, which nothing calls)"
  -- `main` can't call itself: it is the program, not a function (see `translate`)
  let fns := if f == "main" then fns else f :: fns
  let annots ← loopAnnots src b
  -- the locals get names other than those of the global variables
  let used := names ++ loops ++ globals.locals.map (·.2.name) ++ globals.refs.map (·.2)
  let env := { globals with locals := locals ++ globals.locals, fns, annots }
  let (b, rec_) ← if isStub src b then pure (node b (.assert (.bool false)) [], {})
    else body f (resultType == some .void) env used b
  -- an annotation in the body that isn't just before a loop would be ignored
  if let some a := annots.find? fun a => !rec_.annotsUsed.contains a.start then
    let s := a.start
    throw (⟨s, s⟩, "an annotation in a function must be a `loop invariant`, just before its loop")
  let loops := loops ++ rec_.used.filter (·.startsWith "%loop")
  -- the contract of the function, if it has one
  let spec ← match contract with
    | none => pure none
    | some (off, text) =>
      if f == "main" then throw (⟨off, off⟩, "DIVA doesn't support a contract of `main`") else
      -- the C types of the names, to read the fields of structs (`p.x`)
      let nameTypes : List (String × CType) :=
        (resultType.map ((Acsl.result, ·))).toList ++ params.map fun (_, x, (ty, _)) => (x, ty)
      let T : Acsl.Types CType := {
        name? := fun x => nameTypes.lookup x, fields? := globals.fields?, text := globals.typeText }
      match Acsl.parse T f names text off with
      | .ok sp =>
        -- a `void` function gives no result
        if resultType == some .void && (sp.ensures.flatMap (·.term.vars)).contains sp.result then
          throw (⟨off, off⟩, s!"`{f}` is `void`: its contract can't use `\\result`")
        pure (some sp)
      | .error (p, msg) => throw (⟨p, p⟩, s!"the contract can't be read: {msg}")
  -- what `prove` needs to know: the invariants and the types
  let info : Src.ItemInfo := {
    invariants := rec_.invariants, loops := rec_.loopTypes, joins := rec_.joins,
    bareLoops := rec_.bareLoops,
    params := if types.isEmpty then [Ty.unit] else types.map (·.2),
    result := some result }
  let sp := span t
  let hint (s : Span) (x : String) (ty : Src.Ty) : TypeHint :=
    { start := s.start, stop := s.stop, name := x, ty }
  let lams (xs : List String) := xs.foldr (fun x b => node t (.lam x b.expr) [b]) b
  -- a function that calls itself: `let rec f x = fun y -> body`
  if (calls b.expr).contains f then
    let (x, ys) := match names with
      | x :: ys => (x, ys)
      | [] => ("_", [])
    let e := lams ys
    -- the span of the whole function, so that `spec` can put a contract before it. The
    -- type of `x` is keyed by this span (`Resolve`).
    let l := match e.loc with
      | .node _ ks => Loc.node sp ks
    return (f, .decl (.recFn f x e.expr) spec info, l, types.map (fun (x, ty) => hint sp x ty), b, loops)
  else
    let e := lams (if names.isEmpty then ["_"] else names)
    return (f, .decl (.val f e.expr) spec info, e.loc, types.map (fun (x, ty) => hint sp x ty), b, loops)

/-- The declarations of the file `path` among the top-level declarations `decls` of
    clang's tree. clang writes the file of a position only when it changes from the
    previous position, so the current file is followed from one declaration to the next.
    The declarations that clang adds (`isImplicit`) are left out. -/
def ofFile (path : String) (decls : List Json) : List Json := Id.run do
  let mut file := ""
  let mut out := #[]
  for d in decls do
    let posns := [field d "loc", (field d "range").bind (field · "begin"),
      (field d "range").bind (field · "end")] |>.map (·.map expansion)
    for p in posns do
      if let some f := p.bind (str · "file") then file := f
    let implicit := ((field d "isImplicit").bind (·.getBool?.toOption)).getD false
    if !implicit && file == path then out := out.push d
  return out.toList

/-- The names that the declaration `d` uses: the functions and variables it refers to. -/
partial def usedNames (d : Json) : List String :=
  let here := if kind d == "DeclRefExpr" then
      ((field d "referencedDecl").bind (str · "name")).toList
    else []
  here ++ (inner d).flatMap usedNames

/-- The names of the functions and global variables that the declarations `ds` define. -/
def definedNames (ds : List Json) : List String :=
  ds.filterMap fun d =>
    if kind d == "FunctionDecl" && (inner d).any (kind · == "CompoundStmt") then str d "name"
    else if kind d == "VarDecl" && str d "storageClass" != some "extern" then str d "name"
    else none

/-- The names of the functions that the declarations `ds` declare without a body: their
    prototypes. -/
def declaredNames (ds : List Json) : List String :=
  ds.filterMap fun d =>
    if kind d == "FunctionDecl" && !(inner d).any (kind · == "CompoundStmt") then str d "name"
    else none

/-- The files that the program needs, by their index in `tus`: the files `starts`, the
    files that define a function or a global variable that a needed file uses, and the
    headers (`.h`) that declare a function that a needed file uses. A header may have the
    contracts of the functions. Each file is given by its name and its clang tree. -/
def neededFiles (tus : List (String × Json)) (starts : List Nat) : List Nat := Id.run do
  let decls := tus.map fun (path, tu) => ofFile path (inner tu)
  let defs := (tus.zip decls).map fun ((path, _), ds) =>
    if path.endsWith ".h" then declaredNames ds else definedNames ds
  let uses := decls.map fun ds => (ds.flatMap usedNames).eraseDups
  let mut needed := starts
  let mut todo := starts
  -- each needed file is looked at once, so there are at most `tus.length` rounds
  for _ in [0:tus.length] do
    let some i := todo.head? | break
    todo := todo.tail
    let names := uses.getD i []
    let new := (List.range tus.length).filter fun j =>
      !needed.contains j && (defs.getD j []).any names.contains
    needed := needed ++ new
    todo := todo ++ new
  return needed.mergeSort

/-- The functions `fs` of the file, with their names and positions, ordered so that each
    one comes after the functions that it calls: a function is a `let`, which sees only the
    functions before it. Mutually recursive functions make a group `let rec ... and ...`,
    in the order of the file. The order of the file is kept where it can be. -/
partial def order (fs : List (String × Src.Item × Loc)) : M (List (Src.Item × Loc)) :=
  go [] fs
where
  /-- The functions called by the item `i` of the function `f`, among those of `fs`, other
      than `f` itself. -/
  callees (f : String) (i : Src.Item) : List String :=
    let e := match i with
      | .decl (.val _ e) _ _ | .decl (.recFn _ _ e) _ _ | .decl (.recAnd _ _ e) _ _
      | .expr e _ => e
    (calls e).filter fun g => g != f && fs.any (·.1 == g)
  /-- The functions of `rest` that `g` calls. -/
  next (rest : List (String × Src.Item × Loc)) (g : String) : List String :=
    match rest.find? (·.1 == g) with
    | some (_, i, _) => (callees g i).filter fun h => rest.any (·.1 == h)
    | none => []
  /-- `seen`, then the functions of `rest` that the functions `todo` call, directly or
      through other functions of `rest`. -/
  reachFrom (rest : List (String × Src.Item × Loc)) (seen todo : List String) : List String :=
    match todo with
    | [] => seen
    | g :: todo =>
      let new := (next rest g).filter (!seen.contains ·)
      reachFrom rest (seen ++ new) (todo ++ new)
  /-- `f`, then the functions of `rest` that `f` calls, directly or through other functions
      of `rest`. -/
  reach (rest : List (String × Src.Item × Loc)) (f : String) : List String :=
    reachFrom rest [f] [f]
  /-- The function `f` of a group, as `let rec f x = ...`. A function that doesn't call
      itself is `let f = fun x -> ...` (`function`). It gets the positions of a function that
      calls itself: the span of the whole function, then the positions of the code after
      `fun x`. -/
  toRec : Src.Item × Loc → Src.Item × Loc
    | (.decl (.val f (.lam x e)) sp info, .node s [.node _ ks]) =>
      (.decl (.recFn f x e) sp info, .node s ks)
    | i => i
  /-- The function `f` of a group, but the last: `recAnd`, so that the group goes on with
      the next item. -/
  toAnd : Src.Item × Loc → Src.Item × Loc
    | (.decl (.recFn f x e) sp info, l) => (.decl (.recAnd f x e) sp info, l)
    | i => i
  /-- `rest` ordered, after the functions `done`. -/
  go (done : List String) (rest : List (String × Src.Item × Loc)) : M (List (Src.Item × Loc)) := do
    match rest with
    | [] => return []
    | _ =>
      -- the first function whose callees all come before it
      match rest.find? fun (f, i, _) => (callees f i).all done.contains with
      | some (f, i, l) => return (i, l) :: (← go (f :: done) (rest.filter (·.1 != f)))
      | none =>
        -- a group: the functions that a function `f` calls, when each of them calls `f`
        -- back. Their other callees all come before.
        let isGroup (f : String) := (reach rest f).all fun g => (reach rest g).contains f
        let some (f, _, _) := rest.find? (isGroup ·.1)
          | throw (default, "internal error: no group of functions to order")
        let names := reach rest f
        let grp := rest.filter (names.contains ·.1)
        let items := grp.zipIdx.map fun ((_, i, l), n) =>
          if n + 1 < grp.length then toAnd (toRec (i, l)) else toRec (i, l)
        return items ++ (← go (names ++ done) (rest.filter (!names.contains ·.1)))

/-- The name of the typedef of the struct without a name `d`, among the declarations `ds`:
    `P` for `typedef struct { ... } P`. clang links the typedef to the struct by its id
    (`ownedTagDecl`). -/
def typedefOf (ds : List Json) (d : Json) : Option String := do
  let id ← declId? d
  let t ← ds.find? fun t =>
    kind t == "TypedefDecl" && (inner t).any fun e => ((field e "ownedTagDecl").bind declId?) == some id
  str t "name"

/-- The items of the program, with their positions, and the types of the parameters (for
    `--entry`). The global variables, the functions, then the body of `main` if there is
    one. `main` is the program, not a function, so that `prove` proves that its body
    doesn't fail. Each file of the program is given by its name, the byte of `src` where it
    starts, and its clang tree. `src` is the text of the program, for the contracts.
    `checks` are the checks asked for on the command line. -/
def translate (tus : List (String × Nat × Json)) (src : String) (checks : Checks := {}) :
    M (List (Src.Item × Loc) × List TypeHint) := do
  let mut items := #[]
  -- the global variables, as items, and as names in scope
  let mut vars := #[]
  let mut globals : Env := { checks }
  let mut types := #[]
  let mut main : Option (Src.LExpr × Src.ItemInfo) := none
  -- the declarations of each file, with the byte where the file starts
  let decls := tus.zipIdx.flatMap fun ((path, base, tu), n) =>
    (ofFile path (inner tu)).map fun d => (base, relocate n base d)
  -- the functions of the program (but `main`): each one may call the others
  let fns := decls.filterMap fun (_, d) =>
    if kind d == "FunctionDecl" && (inner d).any (kind · == "CompoundStmt") then
      (str d "name").filter (· != "main")
    else none
  -- the end of the previous declaration: a contract is after it
  let mut prevEnd := 0
  -- the names of the loops so far (`function`)
  let mut loops : List String := []
  -- the contracts written on prototypes, by function
  let mut protos : List (String × (Nat × String)) := []
  -- the global variables that the files define, not only declare with `extern`
  let defined := decls.filterMap fun (_, d) =>
    if kind d == "VarDecl" && str d "storageClass" != some "extern" then str d "name" else none
  -- the structs that each text of a type names, before the typedefs and the fields that
  -- use them: `typedef struct S S;` may come before `struct S { ... }`
  for ((_, _, tu), n) in tus.zipIdx do
    for d in inner tu do
      let complete := (field d "completeDefinition").bind (·.getBool?.toOption) == some true
      if kind d != "RecordDecl" || str d "tagUsed" != some "struct" || !complete then continue
      -- `struct S { ... }` is the type `struct S`, and `typedef struct { ... } P` the type `P`
      let some ty := (str d "name").map (s!"struct {·}") <|> typedefOf (inner tu) d | continue
      let some id := declId? d | continue
      globals := { globals with tags := globals.tags ++ [(ty, relocateId n id)] }
  -- the typedefs and the fields of the structs of each file and its headers (ids moved as
  -- in `relocate`)
  for ((_, _, tu), n) in tus.zipIdx do
    for d in inner tu do
      if kind d == "TypedefDecl" then
        if let some x := str d "name" then
          -- its type, with the typedefs before it: C declares a type before its use
          if let some ty := globals.typeOf? d then
            globals := { globals with typedefs := (x, ty) :: globals.typedefs }
      let complete := (field d "completeDefinition").bind (·.getBool?.toOption) == some true
      if kind d != "RecordDecl" || str d "tagUsed" != some "struct" || !complete then continue
      let some ty := (str d "name").map (s!"struct {·}") <|> typedefOf (inner tu) d | continue
      let some id := declId? d | continue
      let fs := (inner d).filterMap fun f =>
        if kind f != "FieldDecl" then none else do
          let id ← declId? f
          -- a field without a name keeps its place: the fields after it keep their index
          let x := (str f "name").getD ""
          return ({ id := relocateId n id, name := x, ty := globals.typeOf? f } : Field)
      globals := { globals with structs := globals.structs ++ [(relocateId n id, ⟨ty, fs⟩)] }
  -- each `extern` declaration of a defined variable, in a file or in a header, names it
  for ((_, _, tu), n) in tus.zipIdx do
    for d in inner tu do
      let some x := str d "name" | continue
      let some id := declId? d | continue
      if kind d != "VarDecl" || str d "storageClass" != some "extern" || !defined.contains x then
        continue
      match globals.typeOf? d with
      | some (.array (some n)) =>
        globals := { globals with locals := (relocateId n id, { name := x, ty := .array (some n) }) :: globals.locals }
      | some (.int _) => globals := { globals with refs := (relocateId n id, x) :: globals.refs }
      | _ => pure ()
  for (base, d) in decls do
    -- a contract is in the file of its declaration
    prevEnd := max prevEnd base
    match kind d with
    | "FunctionDecl" =>
      let contract ← contractBefore src prevEnd (span d).start
      prevEnd := (span d).stop
      let name := (str d "name").getD ""
      -- a declaration without body (a prototype) declares a function defined after it.
      -- Its contract is the contract of the function.
      if !(inner d).any (kind · == "CompoundStmt") then
        if let some c := contract then
          if (protos.lookup name).isSome then
            throw (⟨c.1, c.1⟩, "a function has only one contract")
          protos := (name, c) :: protos
        continue
      let contract ← match contract, protos.lookup name with
        | some c, some _ => throw (⟨c.1, c.1⟩, "a function has only one contract")
        | some c, none | none, some c => pure (some c)
        | none, none => pure none
      let (f, i, l, ts, b, loops') ← function src contract fns globals loops d
      loops := loops'
      if items.any (·.1 == f) || (f == "main" && main.isSome) then
        throw (span d, s!"`{f}` is defined twice")
      -- the body of `main` is the program, after the functions
      if f == "main" then main := some (b, { i.info with params := [] })
      else
        items := items.push (f, i, l)
        types := types ++ ts
    -- a global variable. Without a value, it is `0`, as in C.
    | "VarDecl" =>
      prevEnd := (span d).stop
      let some id := declId? d | unsupported d "a declaration without an id"
      let some x := str d "name" | unsupported d "a declaration without a name"
      -- declared here, defined in a file (the names of an `extern` are set above)
      if str d "storageClass" == some "extern" then
        unless defined.contains x do
          throw (span d, s!"`{x}` is declared `extern`, but no file of the program defines it")
        continue
      if vars.any (·.1 == x) then throw (span d, s!"`{x}` is defined twice")
      -- an array: zeros, then the values of its list
      match globals.typeOf? d with
      | some (.array (some n)) =>
        let e ← array {} d x n ⟨.var x, .leaf (span d)⟩
        vars := vars.push (x, Item.decl (.val x e.expr) none {}, e.loc)
        globals := { globals with locals := (id, { name := x, ty := .array (some n) }) :: globals.locals }
      -- an integer: a ref
      | some (.int ty) =>
        let v ← match inner d with
          | [e] => expr {} e
          | _ => pure (int d 0)
        let e := node d (.ref 0 v.expr) [v]
        vars := vars.push (x, Item.decl (.val x e.expr) none { result := some (.ref (.machine ty)) }, e.loc)
        globals := { globals with refs := (id, x) :: globals.refs }
      | _ => unsupported d s!"the type `{qualType d}` (only integers and arrays of `int`s)"
    -- a struct: recorded above
    | "RecordDecl" =>
      if str d "tagUsed" != some "struct" then unsupported d "unions"
      prevEnd := (span d).stop
    -- a typedef: recorded above
    | "TypedefDecl" => prevEnd := (span d).stop
    | _ => unsupported d "this declaration (only functions, global variables, structs and typedefs)"
  let program := match main with
    | some (b, info) => [(Item.expr b.expr info, b.loc)]
    | none => []
  return (vars.toList.map (·.2) ++ (← order items.toList) ++ program, types.toList)

end Diva.C
