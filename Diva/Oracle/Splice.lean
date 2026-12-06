import Diva.Frontend.Loc

/-!
# Edits of the user's file (untrusted)

`spec` and `synth` ask the LLM for pieces of text, not for the whole program. DIVA puts
each piece in the file:
- a contract after its function (`after`), or before it in C (`before`);
- a body in place of a stub's body (`replace`).

The rest of the file is unchanged. Positions are byte offsets, as in `Span`.
-/

namespace Diva.Splice

/-- Replace the bytes from `start` to `stop` by `text`. If `start = stop`, insert `text`. -/
structure Edit where
  start : Nat
  stop : Nat
  text : String

/-- The byte is a space, a tab or a line break. -/
def isSpace (b : UInt8) : Bool := b == 32 || b == 9 || b == 10 || b == 13

/-- `stop`, moved back before the spaces just before it. DIVA's parser includes the
    spaces after an item in its span. -/
def codeEnd (bytes : ByteArray) : Nat → Nat
  | 0 => 0
  | i + 1 => if isSpace bytes[i]! then codeEnd bytes i else i + 1

/-- Insert `text` on a new line after the code that ends at `stop`. -/
def after (src : String) (stop : Nat) (text : String) : Edit :=
  let at_ := codeEnd src.toUTF8 stop
  ⟨at_, at_, "\n" ++ text⟩

/-- Insert `text` on a new line before the code that starts at `start`. -/
def before (start : Nat) (text : String) : Edit :=
  ⟨start, start, text ++ "\n"⟩

/-- The bytes of `src` from `start` to `stop`. -/
def slice (src : String) (start stop : Nat) : String :=
  String.Pos.Raw.extract src ⟨start⟩ ⟨stop⟩

/-- The start of the spaces and tabs just before the byte `i`. -/
def indentStart (bytes : ByteArray) : Nat → Nat
  | 0 => 0
  | i + 1 => if bytes[i]! == 32 || bytes[i]! == 9 then indentStart bytes i else i + 1

/-- Insert `text` before the code that starts at `start`. If the code starts its line,
    `text` gets its own line, with the same indentation as the code. -/
def beforeIndented (src : String) (start : Nat) (text : String) : Edit :=
  let bytes := src.toUTF8
  let p := indentStart bytes start
  if p == 0 || bytes[p - 1]! == 10 then ⟨start, start, text ++ "\n" ++ slice src p start⟩
  else ⟨start, start, text ++ " "⟩

/-- Replace the code of the span `sp` by `text`. -/
def replace (src : String) (sp : Span) (text : String) : Edit :=
  ⟨sp.start, codeEnd src.toUTF8 sp.stop, text⟩

/-- `src` with the edits `es`, which must not overlap. -/
def apply (src : String) (es : List Edit) : String :=
  -- last edit first, so that the positions of the other edits stay valid
  let es := es.mergeSort fun a b => a.start ≥ b.start
  es.foldl (fun s e => slice s 0 e.start ++ e.text ++ slice s e.stop s.utf8ByteSize) src

/-- The files `fs` of a text (`SourceMap.files`), after the edits `es` of the text. An edit
    is in the file where it starts. A file starts later by the bytes that the edits before
    it add. -/
def files (fs : List (String × Nat)) (es : List Edit) : List (String × Nat) :=
  fs.map fun (f, base) =>
    let moved := es.foldl (init := base) fun b e =>
      if e.start < base then b + e.text.utf8ByteSize - (e.stop - e.start) else b
    (f, moved)

/-- The program `sm` with the edits `es`, which must not overlap. -/
def applyTo (sm : SourceMap) (es : List Edit) : SourceMap :=
  .make (apply sm.text es) (files sm.files es)

end Diva.Splice
