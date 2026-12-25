(* The OCaml frontend of DIVA (untrusted).

   [ocaml-frontend FILE.ml] parses and type-checks FILE.ml with the OCaml compiler's own
   libraries ([compiler-libs]), translates it to DIVA's core language, and prints the
   result as S-expressions. [ocaml-frontend A.ml B.ml MAIN.ml] does the same for a program
   of several files, in the order of the compiler: each file is a module ([A]) that the
   files after it can use. The S-expressions are in the format of [Diva/Frontend/Sexp.lean]. A construct that it
   doesn't translate stops it, with its position and exit code 1. An OCaml error (a
   syntax or type error) is printed as the compiler prints it, with exit code 2.

   The translation keeps the constructs of DIVA's own syntax, desugared as DIVA's
   parser does ([Diva/Frontend/Parser.lean]): [a && b] is [if a then b else false], [for] is a
   recursive function, ... So on a program in DIVA's syntax, [diva ocaml print] and
   [diva print] give almost the same program.

   The library functions that the program uses and that DIVA doesn't have are written in
   OCaml, in the prelude ([prelude.ml]). The frontend translates the prelude, and adds the
   functions of the prelude that the program uses before the program.

   Build: frontend/ocaml/build.sh *)

open Typedtree

(* A construct that the translation doesn't support, with its position. *)
exception Unsupported of Location.t * string

let unsupported loc fmt =
  Format.kasprintf (fun s -> raise (Unsupported (loc, s))) fmt

(* A contract [(*@ ... *)] that would be ignored, with its position and why. *)
exception Bad_contract of Location.t * string

(**** DIVA's core language ****)

(* [expr] is [Expr] in [Diva/Core/Ast.lean], with the part of the file that each expression
   comes from. [to_sexp] prints it in the format of [Diva/Frontend/Sexp.lean]: it is the only
   place with the names of that format. *)

type op = Add | Sub | Mul | Div | Mod | Eq | Ne | Lt | Le | Gt | Ge | Land | Lor | Lxor | Lsl | Asr

type expr = { loc : Location.t; desc : desc }

and desc =
  | Int of int64
  | Bool of bool
  | Unit
  | Nil
  | Var of string
  | App of expr * expr
  | Lam of string * expr
  | Letin of string * expr * expr
  | Letrec of string * string * expr * expr  (** [let rec f x = b in e] *)
  | Letand of string * string * expr * expr
      (** [let rec f x = b and REST]: [REST] is the rest of the group of mutually
          recursive functions, a [Letand] or a [Letrec] *)
  | Ite of expr * expr * expr
  | Binop of op * expr * expr
  | Cons of expr * expr
  | MatchList of expr * expr * string * string * expr
      (** [match s with [] -> n | x :: xs -> c] *)
  | Assert of expr
  | Alloc of expr * expr  (** [Array.make n v] *)
  | Get of expr * expr
  | Set of expr * expr * expr
  | Len of expr
  | ListLen of expr  (** [List.length l] *)
  | Ref of expr
  | Deref of expr
  | Assign of expr * expr
  | Ctor of string * expr  (** the constructor [C] applied to [v] *)
  | Raise of expr
  | Try of expr * string * expr  (** [try a with k -> h] *)
  | CtorCase of expr * string * string * expr * expr
      (** [match s with C x -> h | _ -> m] *)
  | Record of expr list  (** the record of the fields [[f0; ...; fn]], in order *)
  | Field of expr * int  (** the field [i] of the record [r], from 0 *)
  | Overflow of int * expr
      (** [e], an integer of [bits] bits: DIVA checks that its value fits, if it
          may not ([Overflow.wrap]) *)

(* A contract: its text, and, in a program of several files, where its file starts
   ([base]). *)
type contract = string * int option

(* A type of the program, as DIVA reads it ([Ty] in [Diva/Frontend/Item.lean]). *)
type ty =
  | Ty_machine of int  (** the signed integers of [bits] bits *)
  | Ty_range of int64 * int64  (** the integers from [lo] to [hi], such as a [char] *)
  | Ty_bool
  | Ty_unit
  | Ty_exn
  | Ty_fun
  | Ty_list of ty
  | Ty_ref of ty  (** a ref, with the type of its contents *)
  | Ty_array of ty  (** an array, with the type of its elements *)
  | Ty_tuple of ty list  (** a tuple: the types of its components *)
  | Ty_record of string * field list  (** a record type: its name and its fields *)
  | Ty_variant of (string * ty option) list
      (** the constructors, with the type of their argument if they have one *)
  | Ty_any

(* A field of a record type: its name and its type. A mutable field is a ref. *)
and field = { name : string; ty : ty }

(* The types of the parameters of a function, and of its result. *)
type signature = ty list * ty

(* A top-level item, with its contract, if it has one, and its signature, if it is a
   function. *)
type item =
  | Let_item of string * expr * contract option * signature option
  | Letrec_item of string * string * expr * contract option * signature option
  | Letand_item of string * string * expr * contract option * signature option
      (** a function of a group of mutually recursive functions. The next items are the
          rest of the group, up to a [Letrec_item]. *)
  | Expr_item of expr

let op_name = function
  | Add -> "add"
  | Sub -> "sub"
  | Mul -> "mul"
  | Div -> "div"
  | Mod -> "mod"
  | Eq -> "eq"
  | Ne -> "ne"
  | Lt -> "lt"
  | Le -> "le"
  | Gt -> "gt"
  | Ge -> "ge"
  | Land -> "band"
  | Lor -> "bor"
  | Lxor -> "bxor"
  | Lsl -> "shl"
  | Asr -> "shr"

(* A function of the prelude. *)
type prelude_fn = {
  name : string;
      (** its name in DIVA: the name of the library function it replaces, such
          as [Stdlib.List.length] *)
  item : item;
  deps : prelude_fn list;  (** the functions of the prelude that it uses *)
  inline : (string list * expr) option;
      (** [[@diva.inline]]: its parameters and its body, copied at each call *)
}
(* TODO: a smarter data structure to represent the prelude functions it uses *)

(* A library function that the translation knows. *)
type library_fn =
  | Op of op  (** [+], [=], ... *)
  | Const of int64  (** [max_int], [Int32.zero], ... *)
  | And
  | Or
  | Not
  | Neg  (** [~-] *)
  | Ref
  | Deref
  | Assign
  | Incr
  | Decr
  | Raise
  | Failwith
  | Invalid_arg
  | Ignore
  | Output
      (** [print_int], ...: DIVA computes the argument and prints nothing *)
  | Same
      (** [Char.code] and [Char.unsafe_chr]: the value itself. A [char] is its code. *)
  | Lnot  (** [lnot x] is [-1 - x]: it never overflows *)
  | Shift of [ `Lsl | `Asr | `Lsr ]  (** [lsl], [asr] and [lsr] *)
  | Int_op of int * op
      (** [Int32.add], ...: an operation on integers of [bits] bits *)
  | Int_neg of int
  | Of_int of int
      (** [Int32.of_int]: from an [int] to integers of [bits] bits *)
  | To_int of int
      (** [Int64.to_int]: from integers of [bits] bits to an [int] *)
  | Array_make
  | Array_length
  | List_length
  | Array_get
  | Array_set
  | Prelude of prelude_fn

module SSet = Misc.Stdlib.String.Set
module SMap = Misc.Stdlib.String.Map
module ISet = Set.Make (Int)

(**** State ****)

(* The mutable values of the translation. *)

(* The code being translated is the prelude, which isn't in the file. *)
let in_prelude = ref false

(* The library functions that the translation knows, by their path. The functions of
   the prelude are added when the prelude is translated. *)
let library_paths : library_fn Path.Map.t ref = ref Path.Map.empty

(* The functions of the prelude translated so far, by the [Uid.t] of their definition.
   Each use of a function, as [f] or as [M.f], carries this [Uid.t]. *)
let prelude_fns : prelude_fn Shape.Uid.Tbl.t = Shape.Uid.Tbl.create 64

(* The DIVA names of the functions of the prelude, by their [Ident.t]. A function's name
   is recorded before its code is translated: a recursive function uses its own name. *)
let prelude_names : string Ident.Tbl.t = Ident.Tbl.create 64

(* The functions of the prelude that the code translated so far uses. *)
let used : prelude_fn list ref = ref []

(* The constructors seen so far, by name, with the [Uid.t] of their declaration. *)
let ctors : (string, Shape.Uid.t) Hashtbl.t = Hashtbl.create 16

(* The types of the parameters, for DIVA's inference: for the parameter of a function
   that no code calls, the analysis assumes its type instead of any value. Each one is
   keyed by the part of the file of its [Lam] and its name. *)
let types : (Location.t * string * ty) list ref = ref []

(* The modules of the files before the current one, and the libraries: the [Ident.t] of
   the module, and its name. The file [a.ml] is the module [A]. The library [mylib] is the
   module [Mylib], and its file [calc.ml] is [Mylib.Calc]. *)
let units : (Ident.t * string) list ref = ref []

(* [A.] while the file [a.ml] is translated, if a file comes after it. Its top-level names
   are then [A.f]. [Mylib.Calc.] for the file [calc.ml] of the library [mylib]. [""] for the
   last file. *)
let unit_prefix = ref ""

(* The DIVA names of the top-level names of the files, such as [A.f], by their
   [Ident.t]. *)
let unit_names : string Ident.Tbl.t = Ident.Tbl.create 64

(* Where the current file starts in the text of the program: its files one after the
   other, each one ending with a newline. *)
let base = ref 0

(* The program has several files. *)
let several_files = ref false

(* The contracts in the [.mli] file of the current file, by the name of their [val], with
   where each one is. *)
let intf_specs : (contract * Location.t) SMap.t ref = ref SMap.empty

(* The text of each file of the program, by its name: an error shows the lines of its
   file ([fail]). *)
let file_texts : string SMap.t ref = ref SMap.empty

(* The path of the type [ref] of the library. Its values are DIVA's refs, not records:
   [{ contents = v }] is [ref v], and [r.contents] is [!r]. *)
let ref_path : Path.t option ref = ref None

(* TODO: maybe use a record to represent the state *)

(**** S-expressions ****)

type sexp = Atom of string | Str of string | List of sexp list

let rec print buf = function
  | Atom a -> Buffer.add_string buf a
  | Str s ->
      Buffer.add_char buf '"';
      String.iter
        (fun c ->
          if Char.equal c '"' || Char.equal c '\\' then Buffer.add_char buf '\\';
          Buffer.add_char buf c)
        s;
      Buffer.add_char buf '"'
  | List xs ->
      Buffer.add_char buf '(';
      List.iteri
        (fun i x ->
          if i > 0 then Buffer.add_char buf ' ';
          print buf x)
        xs;
      Buffer.add_char buf ')'

(* [a] and [b] are the same part of the file: they start and end at the same bytes. *)
let same_loc (a : Location.t) (b : Location.t) =
  Int.equal a.loc_start.pos_cnum b.loc_start.pos_cnum
  && Int.equal a.loc_end.pos_cnum b.loc_end.pos_cnum

(* [e] as [(KIND START STOP args...)], for its part of the file. [START] and [STOP] are bytes of
   the text of the program (see [base]). Code of the prelude has
   no location ([Location.none]) and gets the span [1 0], which DIVA reads as "not in
   the file" ([Span.prelude]). *)
let rec to_sexp (e : expr) =
  let start, stop =
    if same_loc e.loc Location.none then (1, 0)
    else (!base + e.loc.loc_start.pos_cnum, !base + e.loc.loc_end.pos_cnum)
  in
  let node kind args =
    List
      (Atom kind
      :: Atom (string_of_int start)
      :: Atom (string_of_int stop)
      :: args)
  in
  let s = to_sexp in
  match e.desc with
  | Int n -> node "int" [ Atom (Int64.to_string n) ]
  | Bool b -> node "bool" [ Atom (string_of_bool b) ]
  | Unit -> node "unit" []
  | Nil -> node "nil" []
  | Var x -> node "var" [ Str x ]
  | App (f, a) -> node "app" [ s f; s a ]
  | Lam (x, b) -> node "lam" [ Str x; s b ]
  | Letin (x, a, b) -> node "letin" [ Str x; s a; s b ]
  | Letrec (f, x, b, e) -> node "letrec" [ Str f; Str x; s b; s e ]
  | Letand (f, x, b, e) -> node "letand" [ Str f; Str x; s b; s e ]
  | Ite (c, t, f) -> node "ite" [ s c; s t; s f ]
  | Binop (op, a, b) -> node "binop" [ Atom (op_name op); s a; s b ]
  | Cons (a, b) -> node "cons" [ s a; s b ]
  | MatchList (l, n, x, xs, c) ->
      node "matchList" [ s l; s n; Str x; Str xs; s c ]
  | Assert c -> node "assert" [ s c ]
  | Alloc (n, v) -> node "alloc" [ s n; s v ]
  | Get (a, i) -> node "get" [ s a; s i ]
  | Set (a, i, v) -> node "set" [ s a; s i; s v ]
  | Len a -> node "len" [ s a ]
  | ListLen a -> node "listlen" [ s a ]
  | Ref v -> node "ref" [ s v ]
  | Deref r -> node "deref" [ s r ]
  | Assign (r, v) -> node "assign" [ s r; s v ]
  | Ctor (c, v) -> node "ctor" [ Str c; s v ]
  | Raise v -> node "raise" [ s v ]
  | Try (a, k, h) -> node "tryw" [ s a; Str k; s h ]
  | CtorCase (v, c, x, h, m) -> node "ctorCase" [ s v; Str c; Str x; s h; s m ]
  | Record fs -> node "record" (List.map s fs)
  | Field (r, i) -> node "field" [ Atom (string_of_int i); s r ]
  | Overflow (bits, e) -> node "overflow" [ Atom (string_of_int bits); s e ]

(* A contract, as the S-expressions [STR], or [STR START] in a program of several files. *)
let spec_sexp = function
  | Some (s, Some start) -> [ Str s; Atom (string_of_int start) ]
  | Some (s, None) -> [ Str s ]
  | None -> []

(* [t] as [(machine BITS)], [(range LO HI)], [bool], [unit], [exn], [fun], [(list T)],
   [(ref T)], [(array T)], [(record T ...)] for a tuple, [(record "point" ("x" T) ...)]
   for a record, [(variant ("C") ("D" T))] or [any]. *)
let rec ty_to_sexp = function
  | Ty_machine bits -> List [ Atom "machine"; Atom (string_of_int bits) ]
  | Ty_range (lo, hi) ->
      List
        [ Atom "range"; Atom (Int64.to_string lo); Atom (Int64.to_string hi) ]
  | Ty_bool -> Atom "bool"
  | Ty_unit -> Atom "unit"
  | Ty_exn -> Atom "exn"
  | Ty_fun -> Atom "fun"
  | Ty_list t -> List [ Atom "list"; ty_to_sexp t ]
  | Ty_ref t -> List [ Atom "ref"; ty_to_sexp t ]
  | Ty_array t -> List [ Atom "array"; ty_to_sexp t ]
  | Ty_tuple ts -> List (Atom "record" :: List.map ty_to_sexp ts)
  | Ty_record (n, fs) ->
      let field (f : field) = List [ Str f.name; ty_to_sexp f.ty ] in
      List (Atom "record" :: Str n :: List.map field fs)
  | Ty_variant cs ->
      let ctor (c, arg) =
        List
          (Str c :: (match arg with Some t -> [ ty_to_sexp t ] | None -> []))
      in
      List (Atom "variant" :: List.map ctor cs)
  | Ty_any -> Atom "any"

(* The signature of a function, as [(info (params TYPE ...) (result TYPE))]. *)
let info_sexp = function
  | Some (ps, r) ->
      [
        List
          [
            Atom "info";
            List (Atom "params" :: List.map ty_to_sexp ps);
            List [ Atom "result"; ty_to_sexp r ];
          ];
      ]
  | None -> []

let item_to_sexp = function
  | Let_item (f, e, spec, sg) ->
      List ([ Atom "let"; Str f; to_sexp e ] @ spec_sexp spec @ info_sexp sg)
  | Letrec_item (f, x, b, spec, sg) ->
      List
        ([ Atom "letrec"; Str f; Str x; to_sexp b ] @ spec_sexp spec @ info_sexp sg)
  | Letand_item (f, x, b, spec, sg) ->
      List
        ([ Atom "letand"; Str f; Str x; to_sexp b ] @ spec_sexp spec @ info_sexp sg)
  | Expr_item e -> List [ Atom "expr"; to_sexp e ]

(* The item [(types (START STOP "x" TYPE) ...)] of the types [ts], whose positions are
   bytes of the text of the program (see [base]). *)
let types_to_sexp ts =
  List
    (Atom "types"
    :: List.rev_map
         (fun (start, stop, x, t) ->
           List
             [
               Atom (string_of_int start);
               Atom (string_of_int stop);
               Str x;
               ty_to_sexp t;
             ])
         ts)

(**** Building expressions ****)

(* The expression [desc], from the part [loc] of the file. Code of the prelude gets no
   location. *)
let mk loc desc = { loc = (if !in_prelude then Location.none else loc); desc }
let var loc x = mk loc (Var x)
let int loc n = mk loc (Int (Int64.of_int n))
let bool loc b = mk loc (Bool b)
let unit loc = mk loc Unit
let letin loc x a b = mk loc (Letin (x, a, b))
let seq loc a b = letin loc "_" a b
let ite loc c t e = mk loc (Ite (c, t, e))
let binop loc op a b = mk loc (Binop (op, a, b))
let app loc f a = mk loc (App (f, a))
(* [--wrap]: an integer that overflows wraps around, as in OCaml, instead of failing. *)
let wrap = ref false

(* [2^k]. A literal has at most 63 bits: larger powers are products. *)
let rec pow2 loc k =
  if k <= 62 then mk loc (Int (Int64.shift_left 1L k))
  else binop loc Mul (mk loc (Int (Int64.shift_left 1L 62))) (pow2 loc (k - 62))

(* [e], an integer of [bits] bits: checked, or with [--wrap], taken modulo [2^bits], from
   [-2^(bits-1)] to [2^(bits-1) - 1]: [((e + h) mod m + m) mod m - h]. DIVA's [mod] has the
   sign of [e], so [m] is added before the second [mod]. *)
let overflow loc bits e =
  if not !wrap then mk loc (Overflow (bits, e))
  else
    let h = pow2 loc (bits - 1) and m = pow2 loc bits in
    let r = binop loc Mod (binop loc Add e h) m in
    binop loc Sub (binop loc Mod (binop loc Add r m) m) h

(* [a op b] on integers of [bits] bits. A comparison gives a boolean: with [--wrap], it
   isn't taken modulo [2^bits]. *)
let arith loc bits op a b =
  match op with
  | (Eq | Ne | Lt | Le | Gt | Ge) when !wrap -> binop loc op a b
  | _ -> overflow loc bits (binop loc op a b)

(* A new name. Names that start with [%] can't be written in OCaml, so they hide no
   name of the program. The new names of the prelude's code are [%pN], and those of the
   program are [%tN]. So the copies of the prelude's code in the program
   ([[@diva.inline]]) hide no new name of the program. *)
let fresh =
  let t = ref 0 in
  let p = ref 0 in
  fun () ->
    let n = if !in_prelude then p else t in
    incr n;
    Printf.sprintf (if !in_prelude then "%%p%d" else "%%t%d") !n

(* [k e], where [e] is used more than once: [e] itself if it is a name or a literal. *)
let named loc e k =
  match e.desc with
  | Var _ | Int _ -> k e
  | _ ->
      let x = fresh () in
      letin loc x e (k (var loc x))

(* [a lsl k], [a asr k] or [a lsr k]. OCaml leaves a [k] that is negative or at least 63
   unspecified, so it fails: a negative [k] fails in the core, and [k < 63] is checked
   unless [k] is a literal. [lsl] is checked for overflow. [asr] rounds down. [lsr] reads a
   negative [a] as [a + 2^63], its value as an unsigned integer. *)
let shift loc s a k =
  let op k =
    named loc a (fun x ->
        match s with
        | `Lsl -> arith loc 63 Lsl x k
        | `Asr -> binop loc Asr x k
        | `Lsr ->
            let half = pow2 loc 62 in
            let unsigned = binop loc Add (binop loc Add x half) half in
            ite loc (binop loc Le (int loc 0) x) (binop loc Asr x k)
              (ite loc (binop loc Eq k (int loc 0)) x (binop loc Asr unsigned k)))
  in
  match k.desc with
  | Int n when n >= 0L && n < 63L -> op k
  | Int _ -> seq loc (mk loc (Assert (mk loc (Bool false)))) (int loc 0)
  | _ ->
      named loc k (fun k ->
          seq loc (mk loc (Assert (binop loc Lt k (int loc 63)))) (op k))

(**** Types ****)

(* The type [ty] is [int], [char], [Int32.t] or [Int64.t] ([`Int]), [bool], [unit], a
   type variable such as ['a], or another one. *)
let kind env ty =
  match Types.get_desc (Ctype.expand_head env ty) with
  | Tconstr (p, [], _)
    when List.exists (Path.same p)
           [
             Predef.path_int;
             Predef.path_char;
             Predef.path_int32;
             Predef.path_int64;
           ] ->
      `Int
  | Tconstr (p, [], _) when Path.same p Predef.path_bool -> `Bool
  | Tconstr (p, [], _) when Path.same p Predef.path_unit -> `Unit
  | Tvar _ -> `Var
  | _ -> `Other

(* [p] is the type [ref] of the library ([ref_path]). *)
let is_ref_type p =
  match !ref_path with Some q -> Path.same p q | None -> false

(* [l] is the field [contents] of the type [ref]. *)
let is_ref_label (l : Data_types.label_description) =
  match Types.get_desc l.lbl_res with
  | Tconstr (p, _, _) -> is_ref_type p
  | _ -> false

(* The type [t], down to [depth] levels. A type variable is [Ty_any]. *)
let rec type_of env depth (t : Types.type_expr) =
  let sub = type_of env (depth - 1) in
  if Int.equal depth 0 then Ty_any
  else
    match Types.get_desc (Ctype.expand_head env t) with
    | Tconstr (p, [], _) when Path.same p Predef.path_int ->
        Ty_machine Sys.int_size
    | Tconstr (p, [], _) when Path.same p Predef.path_char -> Ty_range (0L, 255L)
    | Tconstr (p, [], _) when Path.same p Predef.path_int32 -> Ty_machine 32
    | Tconstr (p, [], _) when Path.same p Predef.path_int64 -> Ty_machine 64
    | Tconstr (p, [], _) when Path.same p Predef.path_bool -> Ty_bool
    | Tconstr (p, [], _) when Path.same p Predef.path_unit -> Ty_unit
    | Tconstr (p, [], _) when Path.same p Predef.path_exn -> Ty_exn
    | Tconstr (p, [ a ], _) when Path.same p Predef.path_list -> Ty_list (sub a)
    | Tconstr (p, [ a ], _) when Path.same p Predef.path_array -> Ty_array (sub a)
    | Tconstr (p, [ a ], _) when Path.same p Predef.path_option ->
        Ty_variant [ ("None", None); ("Some", Some (sub a)) ]
    | Tconstr (p, [ a ], _) when is_ref_type p -> Ty_ref (sub a)
    | Tconstr (p, _, _) -> (
        (* a variant type of the program. The arguments that use the parameters of the
           type are [Ty_any]. *)
        match Env.find_type p env with
        | { type_kind = Type_variant (cds, _); _ } ->
            let ctor (cd : Types.constructor_declaration) =
              let arg =
                match cd.cd_args with
                | Cstr_tuple [] -> None
                | Cstr_tuple [ a ] -> Some (sub a)
                | Cstr_tuple ts -> Some (Ty_tuple (List.map sub ts))
                | Cstr_record _ -> Some Ty_any
              in
              (Ident.name cd.cd_id, arg)
            in
            Ty_variant (List.map ctor cds)
        | { type_kind = Type_record (lds, _); _ } ->
            (* a mutable field is a ref *)
            let field (ld : Types.label_declaration) =
              let ty =
                match ld.ld_mutable with
                | Mutable -> Ty_ref (sub ld.ld_type)
                | Immutable -> sub ld.ld_type
              in
              { name = Ident.name ld.ld_id; ty }
            in
            Ty_record (Path.name p, List.map field lds)
        | _ | (exception Not_found) -> Ty_any)
    | Ttuple ts -> Ty_tuple (List.map (fun (_, t) -> sub t) ts)
    | Tarrow _ -> Ty_fun
    | _ -> Ty_any

(* Records that the parameter [x] of the [Lam] at [loc] has the type [t]. *)
let record_type loc x env t =
  if not !in_prelude then types := (loc, x, type_of env 3 t) :: !types

(* The number of parameters of [e]: the [Lam]s it starts with. *)
let rec arity e = match e.desc with Lam (_, b) -> 1 + arity b | _ -> 0

(* The signature of the function [vb], whose translation has [n] parameters. [None] if
   it has no parameter. *)
let signature (vb : value_binding) n =
  let env = vb.vb_expr.exp_env in
  let rec go n t =
    if Int.equal n 0 then Some ([], type_of env 3 t)
    else
      match Types.get_desc (Ctype.expand_head env t) with
      | Tarrow (_, a, b, _) ->
          Option.map (fun (ps, r) -> (type_of env 3 a :: ps, r)) (go (n - 1) b)
      | _ -> None
  in
  if Int.equal n 0 then None else go n vb.vb_expr.exp_type

(**** Library functions ****)

(* The library functions that the translation knows, other than the functions of the
   prelude, by their names in [Stdlib]. DIVA's [=] and [<>] work on integers, booleans
   and [()], and its other comparisons only on integers. *)
let library_names =
  let int_module (m, bits, min, max) =
    [
      (m ^ ".add", Int_op (bits, Add));
      (m ^ ".sub", Int_op (bits, Sub));
      (m ^ ".mul", Int_op (bits, Mul));
      (m ^ ".div", Int_op (bits, Div));
      (m ^ ".rem", Int_op (bits, Mod));
      (m ^ ".neg", Int_neg bits);
      (m ^ ".of_int", Of_int bits);
      (m ^ ".to_int", To_int bits);
      (m ^ ".zero", Const 0L);
      (m ^ ".one", Const 1L);
      (m ^ ".minus_one", Const (-1L));
      (m ^ ".max_int", Const max);
      (m ^ ".min_int", Const min);
    ]
  in
  [
    ("+", Op Add);
    ("-", Op Sub);
    ("*", Op Mul);
    ("/", Op Div);
    ("mod", Op Mod);
    ("land", Op Land);
    ("lor", Op Lor);
    ("lxor", Op Lxor);
    ("=", Op Eq);
    ("<>", Op Ne);
    ("<", Op Lt);
    ("<=", Op Le);
    (">", Op Gt);
    (">=", Op Ge);
    ("max_int", Const (Int64.of_int max_int));
    ("min_int", Const (Int64.of_int min_int));
    ("&&", And);
    ("||", Or);
    ("not", Not);
    ("~-", Neg);
    ("ref", Ref);
    ("!", Deref);
    (":=", Assign);
    ("incr", Incr);
    ("decr", Decr);
    ("raise", Raise);
    ("failwith", Failwith);
    ("invalid_arg", Invalid_arg);
    ("ignore", Ignore);
    ("print_int", Output);
    ("print_string", Output);
    ("print_endline", Output);
    ("print_newline", Output);
    ("print_char", Output);
    ("lnot", Lnot);
    ("lsl", Shift `Lsl);
    ("asr", Shift `Asr);
    ("lsr", Shift `Lsr);
    ("Char.code", Same);
    ("Char.unsafe_chr", Same);
    ("Array.make", Array_make);
    ("Array.length", Array_length);
    ("List.length", List_length);
    ("Array.get", Array_get);
    ("Array.set", Array_set);
  ]
  @ int_module
      ("Int32", 32, Int64.of_int32 Int32.min_int, Int64.of_int32 Int32.max_int)
  @ int_module ("Int64", 64, Int64.min_int, Int64.max_int)

(* The path of the value [Stdlib.parts] in [env], if there is one. *)
let stdlib_path env parts =
  match Longident.unflatten ("Stdlib" :: parts) with
  | Some lid -> (
      match Env.find_value_by_name lid env with
      | p, _ -> Some p
      | exception Not_found -> None)
  | None -> None

(* Fill [library_paths] with [library_names]. *)
let init_library env =
  List.iter
    (fun (name, f) ->
      match stdlib_path env (String.split_on_char '.' name) with
      | Some p -> library_paths := Path.Map.add p f !library_paths
      | None -> failwith ("no library function Stdlib." ^ name))
    library_names;
  match Longident.unflatten [ "Stdlib"; "ref" ] with
  | Some lid -> (
      match Env.find_type_by_name lid env with
      | p, _ -> ref_path := Some p
      | exception Not_found -> ())
  | None -> ()

(* The name of [p], such as [Stdlib.mod], from its parts. [Path.name] writes a keyword
   used as a name after [\#]: [Stdlib.\#mod]. *)
let path_name p =
  match Path.flatten p with
  | `Ok (id, parts) -> String.concat "." (Ident.name id :: parts)
  | `Contains_apply -> Path.name p

(**** The prelude ****)

(* A function of the prelude has the name of the library function it replaces:
   [Stdlib.List.length]. The program can't define such a name, so it hides no function
   of the prelude. *)

(* The name of [id] in DIVA: its name in [prelude_names] or [unit_names], or its name in
   OCaml. *)
let local_name id =
  match Ident.Tbl.find_opt prelude_names id with
  | Some n -> n
  | None -> (
      match Ident.Tbl.find_opt unit_names id with
      | Some n -> n
      | None -> Ident.name id)

(* The module [A] of the file [a.ml] of the program, if [m] is one. *)
let unit_name m =
  List.find_map (fun (id, n) -> if Ident.same id m then Some n else None) !units

(* The DIVA name of the module at [p], if it is a module of the program's files, such as
   [Mylib.Calc] for the file [calc.ml] of the library [mylib]. *)
let rec unit_path = function
  | Path.Pident m -> unit_name m
  | Path.Pdot (p, s) -> Option.map (fun n -> n ^ "." ^ s) (unit_path p)
  | _ -> None

(* The DIVA name of the value at [p], if it is in a module of the program's files, such
   as [A.f] or [Mylib.Calc.twice]. *)
let unit_value = function
  | Path.Pdot (m, x) -> Option.map (fun n -> n ^ "." ^ x) (unit_path m)
  | _ -> None

(* The library function at [p], declared by [vd], if the translation knows it. In the
   prelude's code, a function of the prelude is found by the [Uid.t] of [vd]. *)
let known p (vd : Types.value_description) =
  match Shape.Uid.Tbl.find_opt prelude_fns vd.val_uid with
  | Some f -> Some (Prelude f)
  | None -> Path.Map.find_opt p !library_paths

(* The name of [f], recorded in [used]. *)
let use f =
  if not (List.memq f !used) then used := f :: !used;
  f.name

(* The expression or the binding has the attribute [[@name]]. *)
let has_attribute name (attrs : Parsetree.attributes) =
  List.exists (fun (a : Parsetree.attribute) -> String.equal a.attr_name.txt name) attrs

(* The library function [f], if [f] is one that the translation knows. *)
let library f =
  match f.exp_desc with Texp_ident (p, _, vd) -> known p vd | _ -> None

(* [e] is computed without any effect: no error but an overflow, no read or change of
   the store, and it finishes. So it can be computed earlier or later: if two parts
   overflow, both orders give the same error. In a program that DIVA proves never
   fails, nothing overflows. [+], [-], [*] and [~-] can fail only by overflow, which is
   a failed check, a fatal error. [/] and [mod] also fail on [0]. *)
let rec trivial e =
  match e.exp_desc with
  | Texp_ident (Path.Pident _, _, _) | Texp_constant _ | Texp_function _ -> true
  (* [A.f], of the file [a.ml] *)
  | Texp_ident (p, _, _) when Option.is_some (unit_value p) -> true
  | Texp_ident (p, _, vd) -> (
      match known p vd with Some (Prelude _) -> true | _ -> false)
  | Texp_construct (_, _, args) -> List.for_all trivial args
  | Texp_tuple es -> List.for_all (fun (_, e) -> trivial e) es
  | Texp_apply (f, args) -> (
      match library f with
      | Some (Op (Add | Sub | Mul) | Neg) ->
          List.for_all
            (function Asttypes.Nolabel, Arg a -> trivial a | _ -> false)
            args
      | _ -> false)
  | _ -> false

(**** Expressions ****)

(* The name bound by the pattern [p], if [p] is a name, [_] or [()]. *)
let simple_name (p : pattern) =
  match p.pat_desc with
  | Tpat_var (id, _, _) -> Some (Ident.name id)
  (* [(x : t)] is [(_ : t) as x] *)
  | Tpat_alias ({ pat_desc = Tpat_any; _ }, id, _, _, _) -> Some (Ident.name id)
  | Tpat_any -> Some "_"
  | Tpat_construct (_, cd, [], _) when cd.cstr_name = "()" -> Some "_"
  | _ -> None

let pat_name (p : pattern) =
  match simple_name p with
  | Some x -> x
  | None -> unsupported p.pat_loc "this pattern here (only a name, `_` or `()`)"

(**** Constructors and tuples ****)

(* A value of a variant type, such as [option], and an exception are constructors applied
   to an argument: [C] is [Ctor ("C", unit)], [C a] is [Ctor ("C", a)], and [C (a, b)] is
   [Ctor ("C", (a, b))]. A tuple [(a, b)] is the record [Record [a; b]]. A record is the
   record of its fields, in the order of its type. A mutable field is a ref. *)

(* The name of the constructor [cd]. DIVA tells constructors apart by their name
   only, so two constructors with the same name are rejected. *)
let ctor_name loc (cd : Data_types.constructor_description) =
  if cd.cstr_generalized || not (List.is_empty cd.cstr_existentials) then
    unsupported loc "GADTs";
  if Option.is_some cd.cstr_inlined then unsupported loc "records (for now)";
  (match Hashtbl.find_opt ctors cd.cstr_name with
  | Some uid when not (Shape.Uid.equal uid cd.cstr_uid) ->
      unsupported loc
        "two constructors named `%s`: it tells constructors apart by their \
         names only"
        cd.cstr_name
  | _ -> Hashtbl.replace ctors cd.cstr_name cd.cstr_uid);
  cd.cstr_name

(* [e] is a constant, a name, or a constructor or a [raise] of such code: code that is
   copied, rather than put in a function. *)
let rec small_code e =
  match e.desc with
  | Int _ | Bool _ | Unit | Nil | Var _ -> true
  | Ctor (_, v) | Raise v -> small_code v
  | _ -> false

(* The tuple [(a1, ..., an)]. *)
let tuple loc es = mk loc (Record es)

(* OCaml says that the cases of a [match] match every value. *)
let is_total = function Total -> true | Partial -> false

(* What happens when no case of a [match] matches: OCaml raises [Match_failure]. *)
let match_failure loc =
  mk loc (Raise (mk loc (Ctor ("Match_failure", unit loc))))

(* The field [i] of the record or tuple [r]. *)
let field loc r i = mk loc (Field (r, i))

(* The field [l] of the record [r]. *)
let label_field loc r (l : Data_types.label_description) = field loc r l.lbl_pos

(* The components [xs] of a tuple or of a tuple pattern. Labelled tuples are rejected. *)
let unlabelled loc xs =
  List.map
    (function None, x -> x | Some _, _ -> unsupported loc "labelled tuples")
    xs

(* [-a] on integers of [bits] bits. *)
let neg loc bits a = overflow loc bits (binop loc Sub (int loc 0) a)

(* [l] is a mutable field of a record. *)
let is_mutable (l : Data_types.label_description) =
  match l.lbl_mut with Mutable -> true | Immutable -> false

(* [e] uses one of the locals [ids] (or a local of the same name). *)
let uses_names ids (e : expression) =
  let named id = List.exists (fun i -> String.equal (Ident.name i) (Ident.name id)) ids in
  let expr self (e : expression) =
    match e.exp_desc with
    | Texp_ident (Path.Pident id, _, _) when named id -> raise_notrace Exit
    | _ -> Tast_iterator.default_iterator.expr self e
  in
  let it = { Tast_iterator.default_iterator with expr } in
  match it.expr it e with () -> false | exception Exit -> true

(* In [let x = a and y = b], the value [b] that uses a name of [x], if there is one: [b]
   sees the [x] defined before, so [let x = a in let y = b] would be wrong. *)
let uses_earlier vbs =
  let rec go seen = function
    | [] -> None
    | vb :: rest ->
        if uses_names seen vb.vb_expr then Some vb
        else go (seen @ pat_bound_idents vb.vb_pat) rest
  in
  go [] vbs

(**** Structural equality ****)

(* [x = y] on the names [x] and [y] of type [ty]. A list, variant or record type gets a
   recursive function. [defs] maps the enclosing types to their functions. *)
let rec structural_eq loc env defs ty x y =
  let ty = Ctype.expand_head env ty in
  let call f = app loc (app loc (var loc f) (var loc x)) (var loc y) in
  match (kind env ty, Types.get_desc ty) with
  | (`Int | `Bool | `Unit | `Var), _ -> binop loc Eq (var loc x) (var loc y)
  | _, Ttuple ts ->
      fields_eq loc env defs x y (List.map (fun (_, t) -> (t, false)) ts)
  | _, Tarrow _ -> unsupported loc "`=` on functions: OCaml raises an exception"
  | _, Tconstr (p, [ a ], _) when is_ref_type p ->
      ref_eq loc env defs x y a
  | _, Tconstr (p, args, _) -> (
      match
        List.find_opt (fun (t, _) -> Ctype.is_equal env false [ t ] [ ty ]) defs
      with
      | Some (_, f) -> call f
      | None ->
          let f = fresh () and u = fresh () and v = fresh () in
          let defs = (ty, f) :: defs in
          let body =
            if Path.same p Predef.path_list then
              list_eq loc env defs f u v (List.hd args)
            else
              match Env.find_type p env with
              | decl -> decl_eq loc env defs u v decl args
              | exception Not_found -> unsupported loc "`=` on this type"
          in
          mk loc (Letrec (f, u, mk loc (Lam (v, body)), call f)))
  | _ -> unsupported loc "`=` on this type"

(* [x = y] for the fields [tys] of the records [x] and [y]: each field is equal. A field
   [(t, true)] is a ref (a mutable field), whose contents are compared. *)
and fields_eq loc env defs x y tys =
  let eqs =
    List.mapi
      (fun i (t, deref) ->
        let read r =
          let f = field loc (var loc r) i in
          if deref then mk loc (Deref f) else f
        in
        let a = fresh () and b = fresh () in
        letin loc a (read x)
          (letin loc b (read y) (structural_eq loc env defs t a b)))
      tys
  in
  match List.rev eqs with
  | [] -> bool loc true
  | last :: rest ->
      List.fold_left (fun acc e -> ite loc e acc (bool loc false)) last rest

(* [x = y] for the refs [x] and [y], with contents of type [t]: their contents are
   equal. *)
and ref_eq loc env defs x y t =
  let a = fresh () and b = fresh () in
  letin loc a
    (mk loc (Deref (var loc x)))
    (letin loc b
       (mk loc (Deref (var loc y)))
       (structural_eq loc env defs t a b))

(* The body of the function [f] that compares the lists [u] and [v], whose elements have
   the type [t]: both are [[]], or both are [h :: r] with equal heads and tails. *)
and list_eq loc env defs f u v t =
  let h1 = fresh () and r1 = fresh () and h2 = fresh () and r2 = fresh () in
  let cons =
    ite loc
      (structural_eq loc env defs t h1 h2)
      (app loc (app loc (var loc f) (var loc r1)) (var loc r2))
      (bool loc false)
  in
  let nil =
    mk loc (MatchList (var loc v, bool loc true, "_", "_", bool loc false))
  in
  mk loc
    (MatchList
       ( var loc u,
         nil,
         h1,
         r1,
         mk loc (MatchList (var loc v, bool loc false, h2, r2, cons)) ))

(* [u = v] for the values [u] and [v] of the variant or record type [decl], with the
   arguments [args]. Two variants are equal when they have the same constructor and equal
   arguments. Two records are equal when their fields are. *)
and decl_eq loc env defs u v (decl : Types.type_declaration) args =
  let inst t = Ctype.apply env decl.type_params t args in
  match decl.type_kind with
  | Type_variant (cds, _) ->
      (* the last [false] is never reached: [u] has one of the constructors *)
      List.fold_right
        (fun (cd : Types.constructor_declaration) next ->
          let a = fresh () and b = fresh () in
          let same =
            match cd.cd_args with
            | Cstr_tuple [] -> bool loc true
            | Cstr_tuple [ t ] -> structural_eq loc env defs (inst t) a b
            | Cstr_tuple ts ->
                fields_eq loc env defs a b
                  (List.map (fun t -> (inst t, false)) ts)
            | Cstr_record _ ->
                unsupported loc "`=` on a constructor with a record"
          in
          let c = Ident.name cd.cd_id in
          let same_ctor =
            mk loc (CtorCase (var loc v, c, b, same, bool loc false))
          in
          mk loc (CtorCase (var loc u, c, a, same_ctor, next)))
        cds (bool loc false)
  | Type_record (lds, _) ->
      fields_eq loc env defs u v
        (List.map
           (fun (ld : Types.label_declaration) ->
             ( inst ld.ld_type,
               match ld.ld_mutable with Mutable -> true | Immutable -> false ))
           lds)
  | _ -> unsupported loc "`=` on this type"
(* The translation of [e]. The sub-expressions are translated from the first to the
   last, with [let]: OCaml computes the arguments of a function from the last to the
   first. So the first construct that isn't supported is the one reported. *)
let rec expr (e : expression) : expr =
  let loc = e.exp_loc in
  match e.exp_desc with
  | Texp_ident (p, _, vd) -> (
      match (p, known p vd) with
      | _, Some (Prelude f) -> var loc (use f)
      | Path.Pident id, _ -> var loc (local_name id)
      (* [A.f], of the file [a.ml] *)
      | p, _ when Option.is_some (unit_value p) -> var loc (Option.get (unit_value p))
      (* an operator that isn't called, such as [( + )]: [fun a -> fun b -> a + b] *)
      | _, Some (Op op) ->
          let a = fresh () and b = fresh () in
          mk loc
            (Lam (a, mk loc (Lam (b, arith loc 63 op (var loc a) (var loc b)))))
      | _, Some (Const n) -> mk loc (Int n)
      | _ ->
          unsupported loc "the library function `%s`, except when it is called"
            (path_name p))
  | Texp_constant (Const_int n) -> int loc n
  | Texp_constant (Const_int32 n) -> mk loc (Int (Int64.of_int32 n))
  | Texp_constant (Const_int64 n) -> mk loc (Int n)
  | Texp_constant (Const_char c) -> int loc (Char.code c)
  | Texp_constant _ ->
      unsupported loc "this constant (only integers and characters)"
  | Texp_construct (_, cd, args) -> construct loc cd args
  | Texp_let (Recursive, vbs, body) ->
      (* [let rec f x = a and g y = b ... in e]: a chain of [Letand] that ends with a
         [Letrec] *)
      let rec group = function
        | [] -> expr body
        | [ vb ] ->
            let f, x, b = rec_fun vb in
            mk loc (Letrec (f, x, b, expr body))
        | vb :: vbs ->
            let f, x, b = rec_fun vb in
            mk loc (Letand (f, x, b, group vbs))
      in
      group vbs
  | Texp_let (Nonrecursive, vbs, body) ->
      (* [let x = a and y = b in e]: [b] doesn't see [x]. So if [b] uses a name that [x]
         hides, the values go to new names first. The parts are translated in the order
         of the file. *)
      let bind pat v rest =
        match simple_name pat with
        | Some x -> letin loc x (var loc v) (rest ())
        | None -> pattern pat v (rest ()) (match_failure loc)
      in
      let let_value vb rest =
        let a = expr vb.vb_expr in
        match simple_name vb.vb_pat with
        | Some x -> letin loc x a (rest ())
        | None ->
            let v = fresh () in
            letin loc v a (pattern vb.vb_pat v (rest ()) (match_failure loc))
      in
      let rec direct = function
        | [] -> expr body
        | vb :: vbs -> let_value vb (fun () -> direct vbs)
      in
      let rec binds = function
        | [] -> expr body
        | (v, vb) :: vs -> bind vb.vb_pat v (fun () -> binds vs)
      in
      let rec values done_ = function
        | [] -> binds (List.rev done_)
        | vb :: vbs ->
            let a = expr vb.vb_expr in
            let v = fresh () in
            letin loc v a (values ((v, vb) :: done_) vbs)
      in
      if Option.is_none (uses_earlier vbs) then direct vbs else values [] vbs
  | Texp_function (params, body) -> lams loc params body
  | Texp_apply (f, args)
    when List.exists (function _, Omitted () -> true | _, Arg _ -> false) args ->
      (* [f ~y:1], where [f] has a parameter [~x] before [~y]: [fun x -> f x 1]. [f] and
         the given arguments are computed first, as in OCaml. *)
      let given = List.filter_map (function _, Arg a -> Some a | _, Omitted () -> None) args in
      ordered loc (f :: given) (fun vs ->
          let named = List.map (fun v -> (fresh (), v)) vs in
          (* the arguments, in the order of the parameters, and the names of those left out *)
          let rec fill named = function
            | [] -> ([], [])
            | (_, Arg _) :: rest -> (
                match named with
                | (x, _) :: named ->
                    let xs, holes = fill named rest in
                    (var loc x :: xs, holes)
                | [] -> assert false)
            | (_, Omitted ()) :: rest ->
                let h = fresh () in
                let xs, holes = fill named rest in
                (var loc h :: xs, h :: holes)
          in
          match named with
          | (g, _) :: given ->
              let xs, holes = fill given args in
              let call = List.fold_left (app loc) (var loc g) xs in
              let fn = List.fold_right (fun h b -> mk loc (Lam (h, b))) holes call in
              List.fold_right (fun (x, v) e -> letin loc x v e) named fn
          | [] -> assert false)
  | Texp_apply (f, args) ->
      (* the typer puts the arguments in the order of the parameters, and gives [None] or
         [Some v] to an optional parameter. A left-out argument is handled above. *)
      let arg = function
        | _, Arg a -> a
        | _, Omitted () -> assert false
      in
      (* [[@diva.unchecked]]: no overflow check (in the prelude) *)
      let checked = not (has_attribute "diva.unchecked" e.exp_attributes) in
      apply ~checked loc f (List.map arg args)
  | Texp_ifthenelse (c, t, f) ->
      let c = expr c in
      let t = expr t in
      ite loc c t (match f with Some f -> expr f | None -> unit loc)
  | Texp_sequence (a, b) ->
      let a = expr a in
      seq loc a (expr b)
  | Texp_assert (c, _) -> mk loc (Assert (expr c))
  | Texp_match (s, cases, [], partial) ->
      let value (c : computation case) =
        match split_pattern c.c_lhs with
        | Some p, None -> { c with c_lhs = p }
        | _ -> unsupported c.c_lhs.pat_loc "`exception` patterns"
      in
      match_ ~total:(is_total partial) loc s (List.map value cases)
  | Texp_try (a, cases, []) ->
      let k = "%exn" in
      let a = expr a in
      mk loc (Try (a, k, match_cases loc k cases (mk loc (Raise (var loc k)))))
  | Texp_while (c, b) ->
      (* as DIVA's parser: [let rec %while _ = if c then (b; %while ()) else () in
       %while ()] *)
      let c = expr c in
      let next = app loc (var loc "%while") (unit loc) in
      mk loc
        (Letrec
           ("%while", "_", ite loc c (seq loc (expr b) next) (unit loc), next))
  | Texp_for (id, _, lo, hi, dir, b) ->
      (* as DIVA's parser: [let %lo = lo in let %hi = hi in
       let rec %for i = if i <= %hi then (b; %for (i + 1)) else () in %for %lo] *)
      let i = Ident.name id in
      let lo = expr lo in
      let hi = expr hi in
      let cmp, step =
        match dir with Upto -> (Le, Add) | Downto -> (Ge, Sub)
      in
      let next =
        app loc (var loc "%for") (binop loc step (var loc i) (int loc 1))
      in
      let loop =
        mk loc
          (Letrec
             ( "%for",
               i,
               ite loc
                 (binop loc cmp (var loc i) (var loc "%hi"))
                 (seq loc (expr b) next)
                 (unit loc),
               app loc (var loc "%for") (var loc "%lo") ))
      in
      letin loc "%lo" lo (letin loc "%hi" hi loop)
  | Texp_tuple es -> ordered loc (unlabelled loc es) (tuple loc)
  (* the type [ref]: DIVA's refs *)
  | Texp_record { fields = [| (l, def) |]; extended_expression; _ }
    when is_ref_label l -> (
      match (def, extended_expression) with
      | Overridden (_, e), None -> mk loc (Ref (expr e))
      | Overridden (_, e), Some e0 -> seq loc (expr e0) (mk loc (Ref (expr e)))
      | Kept _, Some e0 -> mk loc (Ref (mk loc (Deref (expr e0))))
      | Kept _, None -> assert false)
  | Texp_field (e, _, l) when is_ref_label l -> mk loc (Deref (expr e))
  | Texp_setfield (e, _, l, v) when is_ref_label l ->
      ordered2 loc e v (fun e v -> mk loc (Assign (e, v)))
  | Texp_record { fields; extended_expression; _ } -> (
      let n = Array.length fields in
      let cell i e =
        if is_mutable (fst fields.(i)) then mk loc (Ref e) else e
      in
      (* the fields that are given, in the order of the type *)
      let given =
        List.filter_map
          (function _, Overridden (_, e) -> Some e | _, Kept _ -> None)
          (Array.to_list fields)
      in
      (* the tuple: the fields that are given, and the others from [base] *)
      let build base =
        ordered loc given (fun es ->
            let rec comps i es =
              if Int.equal i n then []
              else
                match (snd fields.(i), es, base) with
                | Overridden _, e :: es, _ -> cell i e :: comps (i + 1) es
                | Kept _, es, Some r ->
                    let x = field loc (var loc r) i in
                    let x =
                      if is_mutable (fst fields.(i)) then mk loc (Deref x)
                      else x
                    in
                    cell i x :: comps (i + 1) es
                | _ -> assert false
            in
            tuple loc (comps 0 es))
      in
      (* [{ e0 with ... }]: [e0] first *)
      match extended_expression with
      | None -> build None
      | Some e0 ->
          let r = fresh () in
          letin loc r (expr e0) (build (Some r)))
  | Texp_field (e, _, l) ->
      let x = label_field loc (expr e) l in
      if is_mutable l then mk loc (Deref x) else x
  | Texp_setfield (e, _, l, v) ->
      ordered2 loc e v (fun e v -> mk loc (Assign (label_field loc e l, v)))
  | Texp_array (_, es) ->
      (* [[|a1; ...; an|]]: an array of [n] copies of [a1], then the others written *)
      ordered loc es (function
        | [] -> mk loc (Alloc (int loc 0, unit loc))
        | e1 :: rest ->
            let t = fresh () in
            let writes =
              List.mapi
                (fun i e -> mk loc (Set (var loc t, int loc (i + 1), e)))
                rest
            in
            letin loc t
              (mk loc (Alloc (int loc (List.length es), e1)))
              (List.fold_right (seq loc) writes (var loc t)))
  | _ -> unsupported loc "this expression"

(* [C args], for the constructor [cd]. *)
and construct loc cd args =
  match (cd.cstr_name, args) with
  | "true", [] -> bool loc true
  | "false", [] -> bool loc false
  | "()", [] -> unit loc
  | "[]", [] -> mk loc Nil
  | "::", [ a; b ] -> ordered2 loc a b (fun a b -> mk loc (Cons (a, b)))
  | _, [] -> mk loc (Ctor (ctor_name loc cd, unit loc))
  | _, [ a ] ->
      let c = ctor_name loc cd in
      mk loc (Ctor (c, arg a))
  | _, args ->
      let c = ctor_name loc cd in
      ordered loc args (fun l -> mk loc (Ctor (c, tuple loc l)))

(* An argument of an exception or of an output function. A string is [()]: DIVA has
   no strings. *)
and arg a =
  match a.exp_desc with
  | Texp_constant (Const_string _) -> unit a.exp_loc
  | _ -> expr a

(* [fun x1 -> ... -> body]. [function cases] adds a parameter. [~x] is an ordinary
   parameter, and [?x] gets an option. [wrap] binds the defaults of [?(x = d)] after the
   last [fun], so that the [fun]s stay together for the analysis. *)
and lams ?(wrap = Fun.id) loc params body =
  match params with
  | p :: ps -> (
      match p.fp_kind with
      | Tparam_pat pat -> (
          match simple_name pat with
          | Some x ->
              record_type loc x pat.pat_env pat.pat_type;
              mk loc (Lam (x, lams ~wrap loc ps body))
          | None ->
              let v = fresh () in
              record_type loc v pat.pat_env pat.pat_type;
              mk loc
                (Lam
                   ( v,
                     pattern pat v (lams ~wrap loc ps body)
                       (match_failure pat.pat_loc) )))
      (* [?(x = d)]: the argument is [Some v], or [None] for the default [d] *)
      | Tparam_optional_default (pat, d) ->
          let v = fresh () in
          record_type loc v pat.pat_env (Predef.type_option pat.pat_type);
          let y = fresh () in
          let value = mk loc (CtorCase (var loc v, "Some", y, var loc y, expr d)) in
          let wrap rest =
            wrap
              (match simple_name pat with
              | Some x -> letin loc x value rest
              | None ->
                  let w = fresh () in
                  letin loc w value (pattern pat w rest (match_failure pat.pat_loc)))
          in
          mk loc (Lam (v, lams ~wrap loc ps body)))
  | [] -> (
      match body with
      | Tfunction_body b -> wrap (expr b)
      | Tfunction_cases { cases; loc = cloc; partial; _ } ->
          let x = fresh () in
          (match cases with
          | c :: _ -> record_type loc x c.c_lhs.pat_env c.c_lhs.pat_type
          | [] -> ());
          mk loc
            (Lam
               ( x,
                 wrap
                   (match_cases ~total:(is_total partial) cloc x cases
                      (match_failure cloc)) )))

(* [let rec f x = b]: the name of the function, its first parameter, and the rest. *)
and rec_fun vb =
  let f =
    match vb.vb_pat.pat_desc with
    | Tpat_var (id, _, _) -> local_name id
    | _ -> pat_name vb.vb_pat
  in
  match vb.vb_expr.exp_desc with
  | Texp_function _ -> (
      match expr vb.vb_expr with
      | { desc = Lam (x, b); loc } ->
          (* the [Lam] of [x] isn't in the result: the type of [x] is keyed by the part
             of the file of the body instead *)
          (match
             List.find_opt
               (fun (l, y, _) -> same_loc l loc && String.equal y x)
               !types
           with
          | Some (_, _, t) -> types := (b.loc, x, t) :: !types
          | None -> ());
          (f, x, b)
      | _ -> assert false)
  | _ -> unsupported vb.vb_loc "`let rec` of a value that isn't a function"

(* The parts [es] of an expression, given to [k]. OCaml computes them from the last to
   the first, and DIVA from the first to the last. The order matters only when two of
   them aren't trivial. Then each one that isn't is first bound by [let], from the
   last to the first. *)
and ordered loc es k =
  if List.length (List.filter (fun e -> not (trivial e)) es) <= 1 then
    k (List.map expr es)
  else
    let parts =
      List.map
        (fun e ->
          if trivial e then (None, expr e) else (Some (fresh ()), expr e))
        es
    in
    let args =
      List.map
        (fun (x, s) -> match x with Some x -> var loc x | None -> s)
        parts
    in
    (* the last part is computed first, so its [let] is the outermost one *)
    List.fold_left
      (fun body (x, s) ->
        match x with Some x -> letin loc x s body | None -> body)
      (k args) parts

(* [ordered] for two parts [a] and [b]. *)
and ordered2 loc a b k =
  ordered loc [ a; b ] (function [ a; b ] -> k a b | _ -> assert false)

(* [k r], where [r] is the reference [e], used twice. *)
and with_name loc e k =
  if trivial e then k (expr e)
  else
    let x = fresh () in
    letin loc x (expr e) (k (var loc x))

(* The call [f args]. Its operations on integers are checked for overflow if [checked]. *)
and apply ?(checked = true) loc f args =
  let call () =
    ordered loc (f :: args) (function
      | f :: args -> List.fold_left (app loc) f args
      | [] -> assert false)
  in
  (* the name of the library function [f], for the errors *)
  let name () =
    match f.exp_desc with Texp_ident (p, _, _) -> path_name p | _ -> "?"
  in
  match (library f, args) with
  | Some (Op op), [ a; b ] ->
      (* On other values than these, DIVA's operators stop the program with a type
         error, so the operation is rejected: it would always fail. On a type
         variable ['a], it is accepted: DIVA's result is OCaml's, or a failure that
         DIVA reports. *)
      (match (op, kind a.exp_env a.exp_type) with
      | _, (`Int | `Var) | (Eq | Ne), (`Bool | `Unit) ->
          ordered2 loc a b (fun a b ->
              if checked then arith loc 63 op a b else binop loc op a b)
      (* structural equality: on lists, tuples, variants and records *)
      | (Eq | Ne), `Other ->
          ordered2 loc a b (fun a' b' ->
              let x = fresh () and y = fresh () in
              let eq = structural_eq loc a.exp_env [] a.exp_type x y in
              let eq =
                match op with
                | Ne -> ite loc eq (bool loc false) (bool loc true)
                | _ -> eq
              in
              letin loc x a' (letin loc y b' eq))
      | _ -> unsupported loc "`%s` on this type" (name ()))
  | Some And, [ a; b ] ->
      let a = expr a in
      ite loc a (expr b) (bool loc false)
  | Some Or, [ a; b ] ->
      let a = expr a in
      ite loc a (bool loc true) (expr b)
  | Some Not, [ a ] -> ite loc (expr a) (bool loc false) (bool loc true)
  | Some Neg, [ a ] -> neg loc 63 (expr a)
  | Some Ref, [ v ] -> mk loc (Ref (expr v))
  | Some Deref, [ r ] -> mk loc (Deref (expr r))
  | Some Assign, [ r; v ] -> ordered2 loc r v (fun r v -> mk loc (Assign (r, v)))
  | Some ((Incr | Decr) as g), [ r ] ->
      let op = match g with Incr -> Add | _ -> Sub in
      with_name loc r (fun r ->
          mk loc (Assign (r, arith loc 63 op (mk loc (Deref r)) (int loc 1))))
  | Some Raise, [ v ] -> mk loc (Raise (expr v))
  | Some ((Failwith | Invalid_arg) as g), [ s ] ->
      let c = match g with Failwith -> "Failure" | _ -> "Invalid_argument" in
      mk loc (Raise (mk loc (Ctor (c, arg s))))
  | Some Ignore, [ a ] -> seq loc (expr a) (unit loc)
  | Some Output, [ a ] -> seq loc (arg a) (unit loc)
  | Some Same, [ a ] -> expr a
  | Some Lnot, [ a ] -> binop loc Sub (int loc (-1)) (expr a)
  | Some (Shift s), [ a; k ] -> ordered2 loc a k (fun a k -> shift loc s a k)
  | Some (Int_op (bits, op)), [ a; b ] ->
      ordered2 loc a b (fun a b -> arith loc bits op a b)
  | Some (Int_neg bits), [ a ] -> neg loc bits (expr a)
  (* [Int32.of_int] wraps an [int] that doesn't fit in 32 bits *)
  | Some (Of_int bits), [ a ] ->
      if bits < 63 then overflow loc bits (expr a) else expr a
  (* [Int64.to_int] wraps an [Int64.t] that doesn't fit in 63 bits *)
  | Some (To_int bits), [ a ] ->
      if bits > 63 then overflow loc 63 (expr a) else expr a
  | Some Array_make, [ n; v ] -> ordered2 loc n v (fun n v -> mk loc (Alloc (n, v)))
  | Some Array_length, [ a ] -> mk loc (Len (expr a))
  | Some List_length, [ a ] -> mk loc (ListLen (expr a))
  | Some Array_get, [ a; i ] -> ordered2 loc a i (fun a i -> mk loc (Get (a, i)))
  | Some Array_set, [ a; i; v ] ->
      ordered loc [ a; i; v ] (function
        | [ a; i; v ] -> mk loc (Set (a, i, v))
        | _ -> assert false)
  | Some (Prelude { inline = Some (ps, body); deps; _ }), _
    when Int.equal (List.length ps) (List.length args) ->
      (* a copy of the code of the function. Each argument gets a new name, and the
         arguments are computed from the last to the first, as in OCaml. Then each
         parameter is defined as its argument. *)
      List.iter (fun g -> ignore (use g)) deps;
      let args = List.map (fun a -> (fresh (), expr a)) args in
      let body =
        List.fold_right2
          (fun p (x, _) b -> letin loc p (var loc x) b)
          ps args body
      in
      List.fold_left (fun b (x, a) -> letin loc x a b) body args
  | Some (Prelude _), _ -> call ()
  (* a known library function with other arguments, or another one *)
  | Some _, _ -> unsupported loc "the library function `%s`" (name ())
  | None, _ -> (
      match f.exp_desc with
      | Texp_ident (p, _, _) when Option.is_some (unit_value p) -> call ()
      | Texp_ident (Path.Pdot _, _, _) ->
          unsupported loc "the library function `%s`" (name ())
      | _ -> call ())

(* [match s with cases]. *)
and match_ ?(total = false) loc s cases =
  (* the name of [s] in the tests: [s] itself if it is a name that no case hides *)
  let bound =
    List.concat_map
      (fun c -> List.map Ident.name (pat_bound_idents c.c_lhs))
      cases
  in
  match s.exp_desc with
  | Texp_ident (Path.Pident id, _, _) when not (List.exists (String.equal (local_name id)) bound)
    ->
      match_cases ~total loc (local_name id) cases (match_failure loc)
  | _ ->
      let v = fresh () in
      let s = expr s in
      letin loc v s (match_cases ~total loc v cases (match_failure loc))

(* The cases of a [match] on the name [v]. [final] is what happens if no case matches:
   it is copied, so it must be small. [[] -> n | x :: xs -> c] (in any order) is DIVA's
   [match] on lists. *)
and match_cases ?(total = false) loc v cases final =
  let ctor (c : value case) =
    match (c.c_lhs.pat_desc, c.c_guard) with
    | Tpat_construct (_, cd, ps, _), None -> Some (cd.cstr_name, ps)
    | _ -> None
  in
  let simple ps = List.for_all (fun p -> Option.is_some (simple_name p)) ps in
  match cases with
  | [ c1; c2 ]
    when match (ctor c1, ctor c2) with
         | Some ("[]", _), Some ("::", ps) | Some ("::", ps), Some ("[]", _) ->
             simple ps
         | _ -> false -> (
      let nil, cons =
        match ctor c1 with Some ("[]", _) -> (c1, c2) | _ -> (c2, c1)
      in
      match ctor cons with
      | Some (_, [ x; xs ]) ->
          let n = expr nil.c_rhs in
          mk loc
            (MatchList (var loc v, n, pat_name x, pat_name xs, expr cons.c_rhs))
      | _ -> assert false)
  | _ -> case_list total loc v cases final

(* The cases, tried one after the other. When a case doesn't match, the next ones are
   tried: they are the code [next], copied if it is [small_code], or else a
   function [%tN] that the case calls. A copy is better for DIVA: the analysis and
   [prove] follow it at the place of the test that failed. If OCaml says that the cases match every value ([total]), the last
   case matches when the others don't: if it binds no name, it isn't tested. *)
and case_list total loc v cases final =
  match cases with
  | [] -> final
  | [ c ]
    when total && Option.is_none c.c_guard
         && List.is_empty (pat_bound_idents c.c_lhs) ->
      expr c.c_rhs
  | c :: rest ->
      let next, define =
        if List.is_empty rest then (final, fun e -> e)
        else
          let code = case_list total loc v rest final in
          if uses c <= 1 || small_code code then (code, fun e -> e)
          else
            let k = fresh () in
            let f = mk loc (Lam ("_", code)) in
            (app loc (var loc k) (unit loc), fun e -> letin loc k f e)
      in
      let ok =
        match c.c_guard with
        | None -> expr c.c_rhs
        | Some g ->
            let g = expr g in
            ite loc g (expr c.c_rhs) next
      in
      define (pattern c.c_lhs v ok next)

(* The number of times the test of the case [c] uses the code for "doesn't match". *)
and uses (c : value case) =
  pat_uses c.c_lhs + if Option.is_none c.c_guard then 0 else 1

and pat_uses (p : pattern) =
  match p.pat_desc with
  | Tpat_any | Tpat_var _ -> 0
  | Tpat_alias (q, _, _, _, _) -> pat_uses q
  | Tpat_constant _ -> 1
  | Tpat_tuple ps -> sum_uses (List.map snd ps)
  | Tpat_record (fs, _) -> sum_uses (List.map (fun (_, _, q) -> q) fs)
  | Tpat_construct (_, cd, ps, _) -> (
      match cd.cstr_name with
      | "()" -> 0
      | "true" | "false" | "[]" -> 1
      (* the test of the constructor, then those of its arguments *)
      | _ -> 1 + sum_uses ps)
  | Tpat_or (_, q, _) -> pat_uses q
  | _ -> 0

(* The uses of the patterns [ps] together. In a tuple, only its components can fail to
   match (see [tuple_pattern]). *)
and sum_uses ps = List.fold_left (fun n p -> n + pat_uses p) 0 ps

(* The test of the pattern [p] on the value of the name [v]: [ok] if it matches, with the
   names of [p] bound, else [ko]. [ko] is copied: it must be small. Its names are names
   that start with [%]: [p] doesn't hide them. *)
and pattern (p : pattern) v ok ko =
  let loc = p.pat_loc in
  match p.pat_desc with
  | Tpat_any -> ok
  | Tpat_var (id, _, _) when String.equal (Ident.name id) v -> ok
  | Tpat_var (id, _, _) -> letin loc (Ident.name id) (var loc v) ok
  | Tpat_alias (q, id, _, _, _) ->
      letin loc (Ident.name id) (var loc v) (pattern q v ok ko)
  | Tpat_constant c ->
      let n =
        match c with
        | Const_int n -> Int64.of_int n
        | Const_char c -> Int64.of_int (Char.code c)
        | Const_int32 n -> Int64.of_int32 n
        | Const_int64 n -> n
        | _ -> unsupported loc "this constant (only integers and characters)"
      in
      ite loc (binop loc Eq (var loc v) (mk loc (Int n))) ok ko
  | Tpat_tuple ps -> tuple_pattern loc (unlabelled loc ps) v ok ko
  | Tpat_construct (_, cd, ps, _) -> (
      match (cd.cstr_name, ps) with
      | "true", [] -> ite loc (var loc v) ok ko
      | "false", [] -> ite loc (var loc v) ko ok
      | "()", [] -> ok
      | "[]", [] -> mk loc (MatchList (var loc v, ok, "_", "_", ko))
      | "::", [ ph; pt ] ->
          let h = name_for ph in
          let t = name_for pt in
          mk loc
            (MatchList
               (var loc v, ko, h, t, pattern ph h (pattern pt t ok ko) ko))
      | _ ->
          let c = ctor_name loc cd in
          let x, inner =
            match ps with
            | [] -> ("_", ok)
            | [ q ] ->
                let x = name_for q in
                (x, pattern q x ok ko)
            | ps ->
                let x = fresh () in
                (x, tuple_pattern loc ps x ok ko)
          in
          mk loc (CtorCase (var loc v, c, x, inner, ko)))
  | Tpat_or (p1, p2, _) -> pattern p1 v ok (pattern p2 v ok ko)
  | Tpat_record ([ (_, l, q) ], _) when is_ref_label l -> (
      match q.pat_desc with
      | Tpat_any -> ok
      | _ ->
          let x = name_for q in
          letin loc x (mk loc (Deref (var loc v))) (pattern q x ok ko))
  | Tpat_record (fs, _) -> (
      match fs with
      | [] -> ok
      | (_, l, _) :: _ ->
          (* a pattern for each field, in the order of the type: [_] if it is missing *)
          let ps =
            List.init (Array.length l.lbl_all) (fun i ->
                match
                  List.find_opt
                    (fun (_, (l : Data_types.label_description), _) ->
                      Int.equal l.lbl_pos i)
                    fs
                with
                | Some (_, _, q) -> q
                | None -> { p with pat_desc = Tpat_any })
          in
          let muts = Array.to_list (Array.map is_mutable l.lbl_all) in
          tuple_pattern ~muts loc ps v ok ko)
  | Tpat_array _ -> unsupported loc "array patterns"
  | _ -> unsupported loc "this pattern"

(* The test of the tuple pattern [(p1, ..., pn)] on [v]: the test of each [pi] on the
   field [i] of [v]. A value of a tuple type is always a record of [n] fields, so reading
   them never fails. [muts] says which fields are refs (the mutable fields of a record):
   the pattern tests their contents. *)
and tuple_pattern ?(muts = []) loc ps v ok ko =
  (* a name of the patterns would hide [v] before its last field is read: read the
     fields from a copy of [v] *)
  let binds_v p =
    List.exists (fun id -> String.equal (Ident.name id) v) (pat_bound_idents p)
  in
  let r = if List.exists binds_v ps then fresh () else v in
  let rec components i ps muts =
    match ps with
    | [] -> ok
    | p :: ps -> (
        let m, muts =
          match muts with m :: ms -> (m, ms) | [] -> (false, [])
        in
        let rest = components (i + 1) ps muts in
        let get = field loc (var loc r) i in
        match p.pat_desc with
        | Tpat_any -> rest
        | _ ->
            let x = name_for p in
            let x = if String.equal x "_" then fresh () else x in
            let v = if m then mk loc (Deref get) else get in
            letin loc x v (pattern p x rest ko))
  in
  let test = components 0 ps muts in
  if String.equal r v then test else letin loc r (var loc v) test

(* The name for the value that the pattern [p] tests: the name of [p] if it is a name,
   else a new name. *)
and name_for (p : pattern) =
  match p.pat_desc with
  | Tpat_var (id, _, _) -> Ident.name id
  | Tpat_any -> "_"
  | _ -> fresh ()

(**** Top-level items ****)

(* The text of the comment at [loc], after spaces and newlines that replace the text
   of the file before it. So a byte of the contract has the same index in this text as
   in the file: an error in the contract has its position in the file. Each byte before
   the comment is one space, or a newline. *)
let comment_text src (loc : Location.t) =
  let start = loc.loc_start.pos_cnum in
  let stop = loc.loc_end.pos_cnum in
  let pad = Buffer.create start in
  String.iteri
    (fun i c ->
      if i < start then Buffer.add_char pad (if Char.equal c '\n' then '\n' else ' '))
    src;
  Buffer.contents pad ^ String.sub src start (stop - start)

(* The text [s] of a comment is the text of a contract [(*@ ... *)]. *)
let is_contract s = String.starts_with ~prefix:"@" s

(* Each item of [items], with the byte where the next item starts. [loc] gives the part of
   the file of an item. For the last item, this byte is [max_int]. *)
let rec with_next (loc : 'a -> Location.t) items =
  match items with
  | [] -> []
  | [ si ] -> [ (si, max_int) ]
  | si :: (n :: _ as rest) -> (si, (loc n).loc_start.pos_cnum) :: with_next loc rest

(* The part of the file of the structure item [si]. *)
let str_loc (si : structure_item) = si.str_loc

(* The contract of the item that ends at [stop]: the first comment [(*@ ... *)]
   between [stop] and [next]. *)
let spec src comments stop next =
  match
    List.find_opt
      (fun (s, (l : Location.t)) ->
        is_contract s
        && l.loc_start.pos_cnum >= stop
        && l.loc_start.pos_cnum < next)
      comments
  with
  | Some (_, l) ->
      Some (comment_text src l, if !several_files then Some !base else None)
  | None -> None

(* The top-level items for [si], whose contract is before [next]. A function without a
   contract gets the contract of its [val] in the [.mli] file. *)
let item src comments next (si : structure_item) =
  (* the contract of the function [x], between the bytes [stop] and [next] *)
  let spec_at stop next x =
    let here = spec src comments stop next in
    let intf = Option.bind x (fun x -> SMap.find_opt x !intf_specs) in
    match (here, intf) with
    | Some c, None | None, Some (c, _) -> Some c
    | None, None -> None
    | Some _, Some (_, l) ->
        raise (Bad_contract (l, "this function also has a contract in the .ml file"))
  in
  (* the contract of the function [x], after [si] *)
  let spec x = spec_at si.str_loc.loc_end.pos_cnum next x in
  (* the top-level names of a file before the last one are [A.f] *)
  let top x = !unit_prefix ^ x in
  (match si.str_desc with
  | Tstr_value (_, vbs) ->
      List.iter
        (fun vb ->
          List.iter
            (fun id -> Ident.Tbl.replace unit_names id (top (Ident.name id)))
            (pat_bound_idents vb.vb_pat))
        vbs
  | _ -> ());
  (* the items of [let p = e], with the contract [spec x] of the name [x] *)
  let value_item spec vb =
    match simple_name vb.vb_pat with
    (* [let _ = e] and [let () = e] define no name: they are the expression [e] *)
    | Some "_" -> [ Expr_item (expr vb.vb_expr) ]
    | Some x ->
        let e = expr vb.vb_expr in
        [ Let_item (top x, e, spec (Some x), signature vb (arity e)) ]
    | None ->
        (* [let p = e]: [e] is named [v], then each name of [p] is defined by a test
           of [p] on [v] *)
        let v = fresh () in
        let loc = vb.vb_loc in
        let test ok = pattern vb.vb_pat v ok (match_failure loc) in
        Let_item (v, expr vb.vb_expr, None, None)
        ::
        (match pat_bound_idents vb.vb_pat with
        | [] -> [ Expr_item (test (unit loc)) ]
        | ids ->
            List.map
              (fun id ->
                Let_item (top (Ident.name id), test (var loc (Ident.name id)), None, None))
              ids)
  in
  match si.str_desc with
  | Tstr_eval (e, _) -> [ Expr_item (expr e) ]
  | Tstr_value (Nonrecursive, vbs) ->
      (* [let x = a and y = b]: [b] doesn't see [x], so it must not use a name that [x]
         hides. The contract of [x] is between its end and [y]. *)
      (match uses_earlier vbs with
      | Some vb ->
          unsupported vb.vb_loc
            "a value of `let ... and ...` that uses a name of the same `let` (for now)"
      | None -> ());
      let rec items = function
        | [] -> []
        | vb :: rest ->
            let spec x =
              match rest with
              | vb' :: _ -> spec_at vb.vb_loc.loc_end.pos_cnum vb'.vb_loc.loc_start.pos_cnum x
              | [] -> spec x
            in
            value_item spec vb @ items rest
      in
      items vbs
  | Tstr_value (Recursive, vbs) ->
      (* [let rec f x = a and g y = b ...]: one item for each function. The contract of
         a function is between its end and the next function. *)
      let stop vb = vb.vb_loc.loc_end.pos_cnum in
      let rec group = function
        | [] -> []
        | [ vb ] ->
            let f, x, b = rec_fun vb in
            let sg = signature vb (1 + arity b) in
            [ Letrec_item (f, x, b, spec (simple_name vb.vb_pat), sg) ]
        | vb :: (vb' :: _ as vbs) ->
            let f, x, b = rec_fun vb in
            let c = spec_at (stop vb) vb'.vb_loc.loc_start.pos_cnum (simple_name vb.vb_pat) in
            Letand_item (f, x, b, c, signature vb (1 + arity b)) :: group vbs
      in
      group vbs
  (* a constructor of a type is rejected where it is used *)
  | Tstr_exception _ | Tstr_type _ | Tstr_attribute _ -> []
  | _ -> unsupported si.str_loc "this declaration"

(* The functions of the prelude [str], in order. [env] is the environment of the
   program: each function that replaces a library function is added to [library_paths],
   with the path of the library function in [env]. *)
let prelude_fns_of env (str : structure) =
  (* [fun x1 -> ... -> fun xn -> body]: the parameters [x1 ... xn] and [body] *)
  let rec params e =
    match e.desc with
    | Lam (x, b) ->
        let xs, body = params b in
        (x :: xs, body)
    | _ -> ([], e)
  in
  (* [path]: the modules of the prelude that contain [str], such as [["List"]] *)
  let rec items path (str : structure) =
    List.concat_map
      (fun si ->
        match si.str_desc with
        | Tstr_value
            ( flag,
              [ ({ vb_pat = { pat_desc = Tpat_var (id, _, uid); _ }; _ } as vb) ]
            ) ->
            let parts = path @ [ Ident.name id ] in
            let name = String.concat "." ("Stdlib" :: parts) in
            Ident.Tbl.replace prelude_names id name;
            used := [];
            let item =
              match flag with
              | Nonrecursive -> Let_item (name, expr vb.vb_expr, None, None)
              | Recursive ->
                  let _, x, b = rec_fun vb in
                  Letrec_item (name, x, b, None, None)
            in
            let inline =
              if has_attribute "diva.inline" vb.vb_attributes then
                match item with
                | Let_item (_, e, _, _) -> Some (params e)
                | _ ->
                    failwith "the prelude has a `let rec` with [@diva.inline]"
              else None
            in
            let f = { name; item; deps = !used; inline } in
            Shape.Uid.Tbl.replace prelude_fns uid f;
            (match stdlib_path env parts with
            | Some p ->
                library_paths := Path.Map.add p (Prelude f) !library_paths
            | None -> ());
            [ f ]
        | Tstr_module
            { mb_id = Some m; mb_expr = { mod_desc = Tmod_structure s; _ }; _ }
          ->
            items (path @ [ Ident.name m ]) s
        | _ -> failwith "the prelude has only `let`s of names and modules")
      str.str_items
  in
  in_prelude := true;
  let fs = items [] str in
  in_prelude := false;
  fs

(* The items of the functions of the prelude [prelude] that [fs] use, and those that
   these use, in order. *)
let needed prelude fs =
  let rec add need f =
    if List.memq f need then need else List.fold_left add (f :: need) f.deps
  in
  let need = List.fold_left add [] fs in
  List.filter_map
    (fun f -> if List.memq f need then Some f.item else None)
    prelude

(* Each contract [(*@ ... *)] of [comments] comes just after a function of [items], and a
   function has at most one. Otherwise a contract would be ignored without a message. *)
let check_contracts comments (items : structure_item list) =
  let has_name si =
    match si.str_desc with
    | Tstr_value (_, [ vb ]) -> (
        match simple_name vb.vb_pat with Some "_" | None -> false | Some _ -> true)
    | _ -> false
  in
  (* each function that may have a contract, with the bytes where its contract may be.
     In [let rec f x = a and g y = b], the contract of [f] is before [and]. *)
  let places =
    List.concat_map
      (fun (si, next) ->
        match si.str_desc with
        | Tstr_value (Recursive, (_ :: _ :: _ as vbs)) ->
            let rec group = function
              | vb :: (vb' :: _ as vbs) ->
                  (vb.vb_loc.loc_end.pos_cnum, vb'.vb_loc.loc_start.pos_cnum) :: group vbs
              | _ -> [ (si.str_loc.loc_end.pos_cnum, next) ]
            in
            group vbs
        | _ -> if has_name si then [ (si.str_loc.loc_end.pos_cnum, next) ] else [])
      (with_next str_loc items)
  in
  let seen = Hashtbl.create 8 in
  List.iter
    (fun (s, (l : Location.t)) ->
      if is_contract s then
        let p = l.loc_start.pos_cnum in
        match List.find_opt (fun (stop, next) -> stop <= p && p < next) places with
        | None -> raise (Bad_contract (l, "a contract must come just after its function"))
        | Some (stop, _) ->
            if Hashtbl.mem seen stop then
              raise (Bad_contract (l, "a function has only one contract"));
            Hashtbl.add seen stop ())
    comments

(* The contracts of the [.mli] file [sg], by the name of their [val], with where each one
   is. [src] is the text of the file, and [start] is where it starts in the text of the
   program. Each contract [(*@ ... *)] comes just after a [val], and a [val] has at most
   one. *)
let intf_contracts src start comments (sg : Parsetree.signature) =
  let contracts = List.filter (fun (s, _) -> is_contract s) comments in
  let misplaced l = raise (Bad_contract (l, "a contract must come just after its `val`")) in
  (* a contract before the first item *)
  (match (contracts, sg) with
  | (_, l) :: _, [] -> misplaced l
  | (_, (l : Location.t)) :: _, si :: _
    when l.loc_start.pos_cnum < si.psig_loc.loc_start.pos_cnum ->
      misplaced l
  | _ -> ());
  let of_item ((si : Parsetree.signature_item), next) =
    let stop = si.psig_loc.loc_end.pos_cnum in
    let after (_, (l : Location.t)) =
      l.loc_start.pos_cnum >= stop && l.loc_start.pos_cnum < next
    in
    match (si.psig_desc, List.filter after contracts) with
    | _, [] -> []
    | Psig_value vd, [ (_, l) ] -> [ (vd.pval_name.txt, ((comment_text src l, Some start), l)) ]
    | Psig_value _, _ :: (_, l) :: _ -> raise (Bad_contract (l, "a `val` has only one contract"))
    | _, (_, l) :: _ -> misplaced l
  in
  let sig_loc (si : Parsetree.signature_item) = si.psig_loc in
  SMap.of_list (List.concat_map of_item (with_next sig_loc sg))

(* Each contract of the [.mli] file, in [specs], is about a function of [items]. *)
let check_intf_contracts specs (items : structure_item list) =
  let defined =
    List.fold_left
      (fun s si ->
        match si.str_desc with
        | Tstr_value (_, [ vb ]) -> (
            match simple_name vb.vb_pat with Some x -> SSet.add x s | None -> s)
        | _ -> s)
      SSet.empty items
  in
  SMap.iter
    (fun x (_, l) ->
      if not (SSet.mem x defined) then
        raise (Bad_contract (l, Printf.sprintf "the .ml file defines no `%s`" x)))
    specs

(* A parsed file: its name, its library if it is in one (dune), its text, where it starts
   in the text of the program (see [base]), its comments, its code, the modules that it
   uses ([qualified_uses]), and the contracts of its [.mli] file ([intf_contracts]). *)
type parsed = {
  pname : string;
  plib : string option;
  psrc : string;
  pstart : int;
  pcomments : (string * Location.t) list;
  ast : Parsetree.structure;
  puses : SSet.t;
  pintf : (contract * Location.t) SMap.t;
}

(* A file of the program, type-checked: the parsed file, its typed code, and, for a file
   before the last one, its module. *)
type file = { parsed : parsed; str : structure; modl : (Ident.t * string) option }

(* The program of the files [files], as S-expressions: the functions of the prelude that it
   uses, then the items of each file, then the types of the parameters. *)
let program prelude several (files : file list) =
  let all_types = ref [] in
  let items_of f =
    let p = f.parsed in
    base := p.pstart;
    several_files := several;
    unit_prefix := (match f.modl with Some (_, m) -> m ^ "." | None -> "");
    intf_specs := p.pintf;
    check_contracts p.pcomments f.str.str_items;
    check_intf_contracts p.pintf f.str.str_items;
    (* printed now: their positions move by the start of this file *)
    let items =
      List.concat_map
        (fun (si, next) -> item p.psrc p.pcomments next si)
        (with_next str_loc f.str.str_items)
      |> List.map item_to_sexp
    in
    (* the types of this file, with their positions in the text of the program *)
    all_types :=
      List.map
        (fun ((l : Location.t), x, t) ->
          (p.pstart + l.loc_start.pos_cnum, p.pstart + l.loc_end.pos_cnum, x, t))
        !types
      @ !all_types;
    types := [];
    (* the files after this one see its module *)
    Option.iter (fun m -> units := m :: !units) f.modl;
    items
  in
  used := [];
  let items = List.concat_map items_of files in
  let prelude = needed prelude !used in
  let buf = Buffer.create 4096 in
  Buffer.add_string buf "(program";
  List.iter
    (fun x ->
      Buffer.add_string buf "\n  ";
      print buf x)
    (List.map item_to_sexp prelude @ items @ [ types_to_sexp !all_types ]);
  Buffer.add_string buf ")\n";
  Buffer.contents buf

(* The length of [t] in the text of the program: DIVA reads the files of a program one
   after the other, each one ending with a newline. A newline is added to a file that
   isn't empty and doesn't end with one. *)
let length_with_newline t =
  let n = String.length t in
  if Int.equal n 0 || Char.equal t.[n - 1] '\n' then n else n + 1

(* The module [A] of the file [a.ml]. *)
let module_name file =
  String.capitalize_ascii (Filename.remove_extension (Filename.basename file))

(* The module of the file [name] of the library [lib]: [Mylib.Calc], or [A] out of a
   library. *)
let file_key lib name =
  match lib with Some l -> l ^ "." ^ module_name name | None -> module_name name

let key p = file_key p.plib p.pname

(* The libraries of the files [args] (each one with its library, if it has one), for
   [Depend]: each library [L] is a module with a module for each of its files. A use of
   [L.M.x] is then a use of [L.M], and a use of [L] alone is a use of all of [L]. *)
let library_map args =
  List.fold_left
    (fun m (lib, name) ->
      match lib with
      | None -> m
      | Some l ->
          let (Depend.Node (s, inner)) =
            match SMap.find_opt l m with
            | Some n -> n
            | None -> Depend.Node (SSet.singleton l, SMap.empty)
          in
          let leaf = Depend.Node (SSet.singleton (file_key lib name), SMap.empty) in
          SMap.add l (Depend.Node (s, SMap.add (module_name name) leaf inner)) m)
    SMap.empty args

(* The modules that the code [ast] of a file of the library [lib] uses, with their library
   ([file_key]), or a library [L] for all of it. [libs] is [library_map]. In a library, a
   module of the library is used by its own name, as dune allows. *)
let qualified_uses libs lib ast =
  Depend.free_structure_names := SSet.empty;
  Depend.add_implementation libs ast;
  let us = !Depend.free_structure_names in
  match lib with
  | None -> us
  | Some l ->
      let siblings =
        match SMap.find_opt l libs with Some (Depend.Node (_, m)) -> m | None -> SMap.empty
      in
      SSet.map (fun u -> if SMap.mem u siblings then l ^ "." ^ u else u) us

(* The first part of the module [u]: [Mylib] for [Mylib.Calc]. *)
let top u = match String.index_opt u '.' with Some i -> String.sub u 0 i | None -> u

(* The files of [files] that the file [main] needs: [main], and the files whose module a
   needed file uses. They stay in the order of [files]. *)
let reachable_files main files =
  let by_key = List.fold_left (fun m p -> SMap.add (key p) p m) SMap.empty files in
  let by_lib =
    List.fold_left
      (fun m p ->
        match p.plib with
        | Some l -> SMap.add l (p :: Option.value (SMap.find_opt l m) ~default:[]) m
        | None -> m)
      SMap.empty files
  in
  (* the files that the module [u] stands for: its file, or all the files of a library *)
  let files_of u =
    Option.to_list (SMap.find_opt u by_key)
    @ Option.value (SMap.find_opt u by_lib) ~default:[]
  in
  let visit (seen, todo) q =
    if SSet.mem (key q) seen then (seen, todo) else (SSet.add (key q) seen, q :: todo)
  in
  let rec go seen = function
    | [] -> seen
    | p :: todo ->
        let seen, todo =
          SSet.fold (fun u acc -> List.fold_left visit acc (files_of u)) p.puses (seen, todo)
        in
        go seen todo
  in
  match List.find_opt (fun p -> String.equal p.pname main) files with
  | Some m ->
      let seen = go (SSet.singleton (key m)) [ m ] in
      List.filter (fun p -> SSet.mem (key p) seen) files
  | None -> files

(* A part of the program: a file, or the files of a library. A library [mylib] is the
   module [Mylib], with a module for each of its files. *)
type part = File of parsed | Library of string * parsed list

(* The module of the part [p]. *)
let part_name = function File p -> module_name p.pname | Library (l, _) -> l

(* The parts that the part [p] uses, by their module. *)
let part_uses = function
  | File p -> SSet.map top p.puses
  | Library (l, ps) ->
      List.fold_left (fun s p -> SSet.union s (SSet.map top p.puses)) SSet.empty ps
      |> SSet.remove l

(* The items [xs], each one after the items it uses (Kahn's topological sort). [name]
   gives the module of an item, and [uses] the modules it uses. Among the items that are
   ready, the first one given comes first. Items in a cycle stay in the order given, at
   the end: the type checker then reports the cycle. *)
let sort_by name uses xs =
  let xs = Array.of_list xs in
  let n = Array.length xs in
  let index = ref SMap.empty in
  Array.iteri (fun i x -> index := SMap.add (name x) i !index) xs;
  (* [users.(j)]: the items that use the item [j]. [missing.(i)]: the number of items
     that the item [i] uses and that aren't placed yet. *)
  let users = Array.make n [] in
  let missing = Array.make n 0 in
  Array.iteri
    (fun i x ->
      SSet.iter
        (fun u ->
          match SMap.find_opt u !index with
          | Some j when not (Int.equal i j) ->
              users.(j) <- i :: users.(j);
              missing.(i) <- missing.(i) + 1
          | _ -> ())
        (uses x))
    xs;
  let place ready i =
    missing.(i) <- missing.(i) - 1;
    if Int.equal missing.(i) 0 then ISet.add i ready else ready
  in
  let rec go ready placed =
    match ISet.min_elt_opt ready with
    | None -> List.rev placed
    | Some i -> go (List.fold_left place (ISet.remove i ready) users.(i)) (xs.(i) :: placed)
  in
  let ready = ref ISet.empty in
  Array.iteri (fun i _ -> if Int.equal missing.(i) 0 then ready := ISet.add i !ready) xs;
  let sorted = go !ready [] in
  let cycle = List.filteri (fun i _ -> missing.(i) > 0) (Array.to_list xs) in
  sorted @ cycle

(* The module [name] whose code is [str]. *)
let module_item name str =
  Ast_helper.Str.module_
    (Ast_helper.Mb.mk (Location.mknoloc (Some name)) (Ast_helper.Mod.structure str))

(* The [Ident.t] and the typed items of the module [module M = struct ... end] at [si]. *)
let module_of (si : structure_item) =
  match si.str_desc with
  | Tstr_module { mb_id = Some id; mb_expr = { mod_desc = Tmod_structure s; _ }; _ } ->
      Some (id, s)
  | _ -> None

(* The argument [Mylib:lib/a.ml]: the library [Mylib] and the file [lib/a.ml]. A file out
   of a library has no [:]. *)
let split_arg arg =
  match String.index_opt arg ':' with
  | Some i -> (Some (String.sub arg 0 i), String.sub arg (i + 1) (String.length arg - i - 1))
  | None -> (None, arg)

(* The files [args], type-checked in [env]. An argument [Mylib:lib/a.ml] is a file of the
   library [Mylib]. They are checked as one program: each part (a file or a library) but
   the last is a module [module A = struct ... end], then come the items of the last file.
   The parts are first sorted, so that each part comes after the parts it uses, and so
   are the files of each library. With a file [main], only the parts that it needs are
   kept. A [.mli] file gives the contracts of its [.ml] file. *)
let check_files env ?main args =
  let args = List.map split_arg args in
  let is_intf name = Filename.check_suffix name ".mli" in
  let libs_map = library_map (List.filter (fun (_, name) -> not (is_intf name)) args) in
  (* the text of each file, read once, and where it starts: where the files before it on
     the command line end *)
  let read start (plib, name) =
    let src = In_channel.with_open_bin name In_channel.input_all in
    (start + length_with_newline src, (plib, name, src, start))
  in
  let sources = snd (List.fold_left_map read 0 args) in
  file_texts :=
    List.fold_left (fun m (_, name, src, _) -> SMap.add name src m) SMap.empty sources;
  (* the lexer of the text [src] of the file [name] *)
  let lexer name src =
    let lexbuf = Lexing.from_string src in
    Location.init lexbuf name;
    lexbuf
  in
  (* the contracts of each [.mli] file, by its module ([file_key]) *)
  let intfs =
    List.fold_left
      (fun m (plib, name, src, start) ->
        if not (is_intf name) then m
        else
          let sg = Parse.interface (lexer name src) in
          SMap.add (file_key plib name) (intf_contracts src start (Lexer.comments ()) sg) m)
      SMap.empty sources
  in
  let parse (plib, pname, psrc, pstart) =
    let ast = Parse.implementation (lexer pname psrc) in
    let pcomments = Lexer.comments () in
    let puses = qualified_uses libs_map plib ast in
    let pintf =
      Option.value (SMap.find_opt (file_key plib pname) intfs) ~default:SMap.empty
    in
    { pname; plib; psrc; pstart; pcomments; ast; puses; pintf }
  in
  let files =
    List.filter_map
      (fun ((_, name, _, _) as s) -> if is_intf name then None else Some (parse s))
      sources
  in
  (* the libraries, in the order of their first file *)
  let libs =
    List.fold_left
      (fun ls (lib, _) ->
        match lib with
        | Some l when not (List.exists (String.equal l) ls) -> ls @ [ l ]
        | _ -> ls)
      [] args
  in
  let in_lib l p = match p.plib with Some m -> String.equal l m | None -> false in
  let files = match main with Some m -> reachable_files m files | None -> files in
  let parts =
    List.filter_map
      (fun l ->
        match List.filter (in_lib l) files with
        | [] -> None
        | ps -> Some (Library (l, sort_by key (fun p -> p.puses) ps)))
      libs
    @ List.filter_map (fun p -> if Option.is_none p.plib then Some (File p) else None) files
    |> sort_by part_name part_uses
  in
  let rec code = function
    | [] -> []
    | [ File last ] -> last.ast
    | File p :: rest -> module_item (module_name p.pname) p.ast :: code rest
    | Library (l, ps) :: rest ->
        module_item l (List.map (fun p -> module_item (module_name p.pname) p.ast) ps)
        :: code rest
  in
  let str, _, _, _, _ = Typemod.type_structure env (code parts) in
  (* the file [p], whose module is at [si], in the part whose prefix is [prefix] *)
  let file_of prefix p si =
    match module_of si with
    | Some (id, s) -> { parsed = p; str = s; modl = Some (id, prefix ^ module_name p.pname) }
    | None -> failwith "the module of a file is missing"
  in
  (* the typed items of each file, from the items of the program *)
  let rec split parts (items : structure_item list) =
    match (parts, items) with
    | [], _ -> []
    | [ File p ], _ -> [ { parsed = p; str = { str with str_items = items }; modl = None } ]
    | File p :: rest, si :: items -> file_of "" p si :: split rest items
    | Library (l, ps) :: rest, si :: items -> (
        match module_of si with
        | Some (id, s) ->
            (* the parts after the library see its module *)
            units := (id, l) :: !units;
            List.map2 (file_of (l ^ ".")) ps s.str_items @ split rest items
        | None -> failwith "the module of a library is missing")
    | _ :: _, [] -> failwith "the module of a file is missing"
  in
  split parts str.str_items

(* The column of the byte [cnum] of [src], whose line starts at the byte [bol]: the
   characters before it on its line, plus 1, as in DIVA's messages. A character of UTF-8
   is one byte that doesn't continue a character (not [0b10xxxxxx]). *)
let column src bol cnum =
  let n = ref 0 in
  for i = bol to min cnum (String.length src) - 1 do
    if Char.code src.[i] land 0xC0 <> 0x80 then incr n
  done;
  !n + 1

(* [loc] as DIVA prints a place: [file:line:col-col], or [file:line:col-line:col] over
   several lines, from the first character to the last one. *)
let place (loc : Location.t) =
  let s = loc.loc_start and e = loc.loc_end in
  let src = Option.value (SMap.find_opt s.pos_fname !file_texts) ~default:"" in
  let c1 = column src s.pos_bol s.pos_cnum in
  (* the column after the last character, minus 1 *)
  let c2 = column src e.pos_bol e.pos_cnum - 1 in
  if s.pos_lnum = e.pos_lnum then Printf.sprintf "%s:%d:%d-%d" s.pos_fname s.pos_lnum c1 (max c1 c2)
  else Printf.sprintf "%s:%d:%d-%d:%d" s.pos_fname s.pos_lnum c1 e.pos_lnum c2

(* The two lines printed under a message about [loc], as clang and DIVA print them: the
   line where [loc] starts, with its number, then [^] under the code of [loc]. A span over
   several lines gets [^] up to the end of its first line. *)
let excerpt (loc : Location.t) =
  let s = loc.loc_start and e = loc.loc_end in
  let src = Option.value (SMap.find_opt s.pos_fname !file_texts) ~default:"" in
  let bol = min s.pos_bol (String.length src) in
  let eol = Option.value (String.index_from_opt src bol '\n') ~default:(String.length src) in
  let eol = if eol > bol && src.[eol - 1] = '\r' then eol - 1 else eol in
  let line = String.sub src bol (eol - bol) in
  let c1 = column src bol s.pos_cnum in
  let stop = if s.pos_lnum = e.pos_lnum then column src bol e.pos_cnum else column src bol eol in
  (* under the code before [loc]: a tab under each tab, so that the [^] line up *)
  let pad = Buffer.create 16 in
  String.iteri
    (fun i ch ->
      if i < min s.pos_cnum eol - bol && Char.code ch land 0xC0 <> 0x80 then
        Buffer.add_char pad (if ch = '\t' then '\t' else ' '))
    line;
  let num = string_of_int s.pos_lnum in
  (* the width of the column of line numbers, as in clang *)
  let width = max 4 (String.length num) in
  [
    Printf.sprintf "%s%s | %s" (String.make (width + 1 - String.length num) ' ') num line;
    Printf.sprintf "%s| %s%s" (String.make (width + 2) ' ') (Buffer.contents pad)
      (String.make (max 1 (stop - c1)) '^');
  ]

(* Print the error [r] as DIVA prints its messages: [file:line:col-col: message], then the
   source line under it ([excerpt]). Then stop with the exit code [code]. Each of its
   sub-messages, such as where a type comes from, is printed the same way. *)
let fail code (r : Location.report) =
  let print (m : Location.msg) =
    let text = Format.asprintf "%a" Format_doc.Doc.format m.txt in
    if m.loc.loc_ghost || same_loc m.loc Location.none then prerr_endline text
    else begin
      prerr_endline (place m.loc ^ ": " ^ text);
      List.iter prerr_endline (excerpt m.loc)
    end
  in
  print r.main;
  List.iter print r.sub;
  exit code

let () =
  let main = ref None in
  let names = ref [] in
  let usage = "usage: ocaml-frontend [--main FILE.ml] FILE.ml ..." in
  let options =
    [
      ( "--main",
        Arg.String (fun m -> main := Some m),
        "FILE.ml the file of the program, whose items are run" );
      ("--wrap", Arg.Set wrap, " an integer that overflows wraps around, as in OCaml");
    ]
  in
  Arg.parse options (fun n -> names := n :: !names) usage;
  let names = List.rev !names in
  if List.is_empty names then begin
    Arg.usage options usage;
    exit 2
  end;
  Compmisc.init_path ();
  let env = Compmisc.initial_env () in
  init_library env;
  (* the prelude, in the same environment as the program: OCaml's standard library *)
  let prelude =
    let lexbuf = Lexing.from_string Prelude_text.text in
    Lexing.set_filename lexbuf "prelude.ml";
    let str, _, _, _, _ =
      Typemod.type_structure env (Parse.implementation lexbuf)
    in
    prelude_fns_of env str
  in
  match check_files env ?main:!main names with
  | exception Bad_contract (loc, msg) -> fail 1 (Location.errorf ~loc "%s" msg)
  | exception e -> (
      match Location.error_of_exn e with
      | Some (`Ok r) -> fail 2 r
      | _ ->
          Location.report_exception Format.err_formatter e;
          exit 2)
  | files -> (
      match program prelude (List.length names > 1) files with
      | out -> print_string out
      | exception Unsupported (loc, msg) ->
          fail 1 (Location.errorf ~loc "DIVA doesn't support %s" msg)
      | exception Bad_contract (loc, msg) -> fail 1 (Location.errorf ~loc "%s" msg))
