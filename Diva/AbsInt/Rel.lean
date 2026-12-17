/-!
# Relations (generic)

Facts of any kind `F` about terms of any type `T`, whose values are in `V`, such as
`x - y ∈ [0, 5]` or `x = y`. A kind of fact is an instance of `Relation`: what a fact means
(`holds`), with its operations and their proofs. Propagators derive new facts from known
ones, each with its proof. So any list of propagators, run any number of times, gives only
facts that hold. To add one, write it with its proof and put it in the list given to `close`.
-/

namespace Diva.AbsInt

/-- Facts of the kind `F`, about terms of type `T` whose values are in `V`. -/
class Relation (F : Type) (T V : outParam Type) where
  /-- `f` holds when each term has the value `v` gives it. -/
  holds : (T → V) → F → Prop
  /-- The terms `f` is about. -/
  terms : F → List T
  /-- `f` gives `g`. -/
  implies : F → F → Bool
  /-- One fact that says what `f` and `g` both say, if there is one, such as the meet of two
      ranges of the same difference. -/
  merge : F → F → Option F
  /-- `f` holds whatever the values, such as `x - x ∈ [0, 0]`. -/
  trivial : F → Bool
  implies_sound : ∀ {v f g}, implies f g = true → holds v f → holds v g
  merge_sound : ∀ {v f g h}, merge f g = some h → holds v f → holds v g → holds v h
  trivial_sound : ∀ {v f}, trivial f = true → holds v f

/-- A rule that gives new facts from the facts `fs`, with the proof that they hold. -/
structure Propagator (F T V : Type) [Relation F T V] where
  run : List F → List F
  sound : ∀ v fs, (∀ f ∈ fs, Relation.holds v f) → ∀ f ∈ run fs, Relation.holds v f

namespace Relation
variable {F T V : Type} [Relation F T V] [DecidableEq T]

/-- `fs` with the fact `f`: merged into a fact it merges with, else added. Unchanged if a
    fact of `fs` gives `f`. -/
def insert (fs : List F) (f : F) : List F :=
  if fs.any (implies · f) then fs
  else match fs.findSome? fun g => (merge g f).map (g, ·) with
    | some (g, h) => h :: fs.filter fun k => !(implies k g && implies g k)
    | none => f :: fs

/-- The facts of `fs` connected to the terms `ts`: they share a term with them, or with
    another connected fact. -/
def connected (fs : List F) (ts : List T) : List F :=
  let ts := (List.range fs.length).foldl (init := ts) fun ts _ =>
    (ts ++ (fs.filter fun f => (terms f).any ts.contains).flatMap terms).eraseDups
  fs.filter fun f => (terms f).any ts.contains

/-- `fs` and the facts that the propagators `ps` give, until there are no new ones, in at
    most as many rounds as there are terms. -/
def close (ps : List (Propagator F T V)) (fs : List F) : List F :=
  let n := (fs.flatMap terms).eraseDups.length
  let start := fs.foldl insert []
  (List.range n).foldl (init := start) fun fs _ =>
    (ps.flatMap (·.run fs)).foldl insert fs

/-- The facts `fs` give `q`, with the facts that the propagators `ps` add. -/
def entails (ps : List (Propagator F T V)) (fs : List F) (q : F) : Bool :=
  trivial q || (close ps (connected fs (terms q))).any (implies · q)

end Relation

end Diva.AbsInt
