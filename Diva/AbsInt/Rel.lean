/-!
# Relations (generic)

Facts of any kind `F` about pairs of terms of any type `T`, whose values are in `V`, such
as `x - y ∈ [0, 5]` or `y = 2 * x + 1`. A kind of fact is an instance of `Relation`: what a
fact means (`holds`), with its operations and their proofs. Facts that chain compose: a fact
from `a` to `b` and one from `b` to `c` give one from `a` to `c`. `reach` follows these chains
from one term, as shortest paths (Bellman-Ford): it never builds the facts of every pair.

Propagators derive more facts from the known ones, each with its proof, such as the flip
`b - a ∈ -d` of `a - b ∈ d`. To add one, write it with its proof and put it in the list
given to `saturate`.
-/

namespace Diva.AbsInt

/-- Facts of the kind `F`, from a term to another, of type `T`, whose values are in `V`. -/
class Relation (F : Type) (T V : outParam Type) where
  /-- `f` holds when each term has the value `v` gives it. -/
  holds : (T → V) → F → Prop
  /-- The term `f` goes from. -/
  src : F → T
  /-- The term `f` goes to. -/
  dst : F → T
  /-- `f` gives `g`. -/
  implies : F → F → Bool
  /-- One fact that says what `f` and `g` both say, if there is one, such as the meet of two
      ranges of the same difference. -/
  merge : F → F → Option F
  /-- One fact that holds when `f` or `g` holds, if there is one, such as the join of two
      ranges of the same difference. -/
  join : F → F → Option F
  /-- The fact from `src f` to `dst g`, if `dst f = src g`. -/
  compose : F → F → Option F
  /-- `f` holds whatever the values, such as `x - x ∈ [0, 0]`. -/
  trivial : F → Bool
  /-- `f` never holds, such as `x - x ∈ [1, 2]`: the facts that give it contradict. -/
  empty : F → Bool
  implies_sound : ∀ {v f g}, implies f g = true → holds v f → holds v g
  merge_sound : ∀ {v f g h}, merge f g = some h → holds v f → holds v g → holds v h
  join_sound : ∀ {v f g h}, join f g = some h → holds v f ∨ holds v g → holds v h
  compose_sound : ∀ {v f g h}, compose f g = some h → holds v f → holds v g → holds v h
  trivial_sound : ∀ {v f}, trivial f = true → holds v f
  empty_sound : ∀ {v f}, empty f = true → ¬ holds v f

/-- A rule that gives new facts from the facts `fs`, with the proof that they hold. -/
structure Propagator (F T V : Type) [Relation F T V] where
  run : List F → List F
  sound : ∀ v fs, (∀ f ∈ fs, Relation.holds v f) → ∀ f ∈ run fs, Relation.holds v f

namespace Relation
variable {F T V : Type} [Relation F T V] [DecidableEq T]

/-- The terms of `f`. -/
def terms (f : F) : List T := [src f, dst f]

/-- `fs` and the facts that the propagators `ps` give from them. -/
def saturate (ps : List (Propagator F T V)) (fs : List F) : List F :=
  fs ++ ps.flatMap (·.run fs)

/-- `fs` with the fact `f`: merged into a fact it merges with, else added. Unchanged if a
    fact of `fs` gives `f`. -/
def insert (fs : List F) (f : F) : List F :=
  if fs.any (implies · f) then fs
  else match fs.findSome? fun g => (merge g f).map (g, ·) with
    | some (g, h) => h :: fs.filter fun k => !(implies k g && implies g k)
    | none => f :: fs

/-- The facts of `fs` connected to the terms `ts`: they share a term with them, or with
    another connected fact. Only the terms of `link` connect: a constant doesn't. -/
def connected (link : T → Bool) (fs : List F) (ts : List T) : List F :=
  -- `ts`: the terms reached. `fresh`: those of the last round. A round that adds none stops.
  let rec go : Nat → List T → List T → List T
    | 0, ts, _ => ts
    | k + 1, ts, fresh =>
      let new := ((fs.filter fun f => (terms f).any fresh.contains).flatMap terms).filter
        fun t => link t && !ts.contains t
      if new.isEmpty then ts else go k (ts ++ new.eraseDups) new.eraseDups
  let start := ts.filter link
  let ts := go fs.length start start
  fs.filter fun f => (terms f).any ts.contains

/-- The facts from `s` that chains of facts of `fs` give, one for each term they reach. Each
    round makes the chains one fact longer, so as many rounds as there are terms are enough
    without a contradiction. A round that adds nothing stops. -/
def reach (fs : List F) (s : T) : List F :=
  let n := (fs.flatMap terms).eraseDups.length
  let start := (fs.filter (src · = s)).foldl insert []
  -- `known`: the facts from `s` so far. `fresh`: those of the last round.
  let rec go : Nat → List F → List F → List F
    | 0, known, _ => known
    | k + 1, known, fresh =>
      let next := (fresh.flatMap fun f => fs.filterMap (compose f ·)).foldl insert known
      let added := next.filter fun f => !known.any (implies · f)
      if added.isEmpty then next else go k next added
  go n start start

/-- The facts that hold after one of two branches of an `if`, whose facts are `fs` and `gs`:
    a fact of `fs` joined with one of `gs`. -/
def joinAll (fs gs : List F) : List F := fs.filterMap fun f => gs.findSome? (join f ·)

omit [DecidableEq T] in
theorem joinAll_sound {v : T → V} {fs gs : List F}
    (h : (∀ f ∈ fs, holds v f) ∨ (∀ g ∈ gs, holds v g)) : ∀ k ∈ joinAll fs gs, holds v k := by
  intro k hk
  obtain ⟨f, hf, hfk⟩ := List.mem_filterMap.mp hk
  obtain ⟨g, hg, hgk⟩ := List.exists_of_findSome?_eq_some hfk
  apply join_sound hgk
  rcases h with hfs | hgs
  · exact .inl (hfs f hf)
  · exact .inr (hgs g hg)

/-- The facts `fs` give `q`. -/
def gives (fs : List F) (q : F) : Bool :=
  trivial q || (reach fs (src q)).any (implies · q)

/-- The facts `fs` contradict, through a chain from one of the terms `ts`. -/
def contradict (fs : List F) (ts : List T) : Bool :=
  fs.any empty || ts.any fun t => (reach fs t).any empty

/-! ## Soundness

When the facts `fs` hold, so do the facts that the operations above give from them. -/

section Sound
variable {v : T → V}

/-- The facts of `fs` all hold. -/
def AllHold (v : T → V) (fs : List F) : Prop := ∀ f ∈ fs, holds v f

omit [DecidableEq T] in
theorem insert_sound {fs : List F} {f : F} (hfs : AllHold v fs) (hf : holds v f) :
    AllHold v (insert fs f) := by
  unfold insert
  split
  · exact hfs
  · split
    · rename_i g h hgh
      obtain ⟨a, ha, hm⟩ := List.exists_of_findSome?_eq_some hgh
      obtain ⟨b, hb, hab⟩ := Option.map_eq_some_iff.mp hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact merge_sound hb (hfs a ha) hf
      · exact hfs k (List.mem_filter.mp hk).1
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hf
      · exact hfs k hk

omit [DecidableEq T] in
theorem foldl_insert_sound {acc fs : List F} (hacc : AllHold v acc) (hfs : AllHold v fs) :
    AllHold v (fs.foldl insert acc) := by
  induction fs generalizing acc with
  | nil => exact hacc
  | cons f fs ih =>
    exact ih (insert_sound hacc (hfs f (List.mem_cons_self ..)))
      fun g hg => hfs g (List.mem_cons_of_mem _ hg)

theorem connected_sub {link : T → Bool} {fs : List F} {ts : List T} :
    ∀ f ∈ connected link fs ts, f ∈ fs := by
  intro f hf
  unfold connected at hf
  exact (List.mem_filter.mp hf).1

theorem connected_sound {link : T → Bool} {fs : List F} {ts : List T} (hfs : AllHold v fs) :
    AllHold v (connected link fs ts) :=
  fun f hf => hfs f (connected_sub f hf)

omit [DecidableEq T] in
theorem saturate_sound {ps : List (Propagator F T V)} {fs : List F} (hfs : AllHold v fs) :
    AllHold v (saturate ps fs) := by
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · exact hfs f hf
  · obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hf
    exact p.sound v fs hfs f hp

omit [DecidableEq T] in
theorem reach_go_sound {fs : List F} (hfs : AllHold v fs) :
    ∀ (k : Nat) (known fresh : List F), AllHold v known → AllHold v fresh →
      AllHold v (reach.go fs k known fresh) := by
  intro k
  induction k with
  | zero => intro known _ hk _; exact hk
  | succ k ih =>
    intro known fresh hk hf
    -- the compositions of a fact of `fresh` with a fact of `fs`
    have hc : AllHold v (fresh.flatMap fun f => fs.filterMap (compose f ·)) := by
      intro h hh
      obtain ⟨f, hf', hh⟩ := List.mem_flatMap.mp hh
      obtain ⟨g, hg, hfg⟩ := List.mem_filterMap.mp hh
      exact compose_sound hfg (hf f hf') (hfs g hg)
    have hn := foldl_insert_sound hk hc
    simp only [reach.go]
    split
    · exact hn
    · exact ih _ _ hn fun g hg => hn g (List.mem_filter.mp hg).1

theorem reach_sound {fs : List F} {s : T} (hfs : AllHold v fs) : AllHold v (reach fs s) := by
  have hs : AllHold v ((fs.filter (src · = s)).foldl insert []) :=
    foldl_insert_sound (fun _ h => nomatch h) fun f hf => hfs f (List.mem_filter.mp hf).1
  exact reach_go_sound hfs _ _ _ hs hs

theorem gives_sound {fs : List F} {q : F} (hfs : AllHold v fs) (h : gives fs q = true) :
    holds v q := by
  unfold gives at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact trivial_sound h
  · obtain ⟨f, hf, hfq⟩ := List.any_eq_true.mp h
    exact implies_sound hfq (reach_sound hfs f hf)

theorem contradict_sound {fs : List F} {ts : List T} (hfs : AllHold v fs)
    (h : contradict fs ts = true) : False := by
  unfold contradict at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨f, hf, he⟩ := List.any_eq_true.mp h
    exact empty_sound he (hfs f hf)
  · obtain ⟨t, _, ht⟩ := List.any_eq_true.mp h
    obtain ⟨f, hf, he⟩ := List.any_eq_true.mp ht
    exact empty_sound he (reach_sound hfs f hf)

end Sound

end Relation

end Diva.AbsInt
