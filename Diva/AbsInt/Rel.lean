import Std.Data.HashMap

/-!
# Relations (generic)

Facts of any kind `F` about pairs of terms of any type `T`, whose values are in `V`, such
as `x - y ∈ [0, 5]` or `y = 2 * x + 1`. A kind of fact is an instance of `Relation`: what a
fact means (`holds`), with its operations and their proofs. Facts that chain compose: a fact
from `a` to `b` and one from `b` to `c` give one from `a` to `c`. `reach` follows these chains
from one term, as shortest paths (Bellman-Ford): it never builds the facts of every pair.

A fact is kept in one form. Its other forms, such as the flip `b - a ∈ -d` of `a - b ∈ d`,
are made when a chain needs them (`orient`).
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
  /-- The form of `f` that goes from `t`, if there is one, such as the flip `b - a ∈ -d` of
      `a - b ∈ d` from `b`. -/
  orient : F → T → Option F
  /-- `f` holds whatever the values, such as `x - x ∈ [0, 0]`. -/
  trivial : F → Bool
  /-- `f` never holds, such as `x - x ∈ [1, 2]`: the facts that give it contradict. -/
  empty : F → Bool
  /-- A number that two facts that join share (`join_key`). `joinAll` only tries the facts
      with the key of `f`. -/
  key : F → UInt64
  join_key : ∀ {f g h}, join f g = some h → key f = key g
  /-- A number for the term `t`: a form of `f` from `t` (`orient`) needs the number of an
      end of `f`. `reach` only tries the facts with an end of that number. -/
  termKey : T → UInt64
  /-- `f` has a form from `t` (`orient`), found without building it. -/
  about : F → T → Bool
  about_orient : ∀ f t, about f t = (orient f t).isSome
  orient_key : ∀ {f t g}, orient f t = some g → termKey t = termKey (src f) ∨ termKey t = termKey (dst f)
  implies_sound : ∀ {v f g}, implies f g = true → holds v f → holds v g
  merge_sound : ∀ {v f g h}, merge f g = some h → holds v f → holds v g → holds v h
  join_sound : ∀ {v f g h}, join f g = some h → holds v f ∨ holds v g → holds v h
  compose_sound : ∀ {v f g h}, compose f g = some h → holds v f → holds v g → holds v h
  orient_sound : ∀ {v f t g}, orient f t = some g → holds v f → holds v g
  trivial_sound : ∀ {v f}, trivial f = true → holds v f
  empty_sound : ∀ {v f}, empty f = true → ¬ holds v f


namespace Relation
variable {F T V : Type} [Relation F T V] [DecidableEq T]

/-- The terms of `f`. -/
def terms (f : F) : List T := [src f, dst f]


/-- `fs` with the fact `f`: merged into a fact it merges with, else added. Unchanged if a
    fact of `fs` gives `f`. -/
def insert (fs : List F) (f : F) : List F :=
  if fs.any (implies · f) then fs
  else match fs.findSome? fun g => (merge g f).map (g, ·) with
    | some (g, h) => h :: fs.filter fun k => !(implies k g && implies g k)
    | none => f :: fs

/-- The facts of `fs` connected to the terms `ts`: they are about one of them (`about`), or
    about a term of another connected fact. Only the terms of `link` connect: a constant
    doesn't. -/
def connected (link : T → Bool) (fs : List F) (ts : List T) : List F :=
  -- `ts`: the terms reached. `fresh`: those of the last round. A round that adds none stops.
  let rec go : Nat → List T → List T → List T
    | 0, ts, _ => ts
    | k + 1, ts, fresh =>
      let new := ((fs.filter fun f => fresh.any (about f)).flatMap terms).filter
        fun t => link t && !ts.contains t
      if new.isEmpty then ts else go k (ts ++ new.eraseDups) new.eraseDups
  let start := ts.filter link
  let ts := go fs.length start start
  fs.filter fun f => ts.any (about f)

/-- The facts from `s` that chains of facts of `fs` give, one for each term they reach. Each
    round makes the chains one fact longer, so as many rounds as there are terms are enough
    without a contradiction. Each term counts twice: the forms of a fact (`orient`) may go
    from other terms, such as `-x` for `x`. A round that adds nothing stops. -/
def reach (fs : List F) (s : T) : List F :=
  let n := 2 * (fs.flatMap terms).eraseDups.length
  let start := (fs.filterMap (orient · s)).foldl insert []
  -- `known`: the facts from `s` so far. `fresh`: those of the last round.
  let rec go : Nat → List F → List F → List F
    | 0, known, _ => known
    | k + 1, known, fresh =>
      let next := (fresh.flatMap fun f => fs.filterMap fun g =>
        (orient g (dst f)).bind (compose f ·)).foldl insert known
      let added := next.filter fun f => !known.any (implies · f)
      if added.isEmpty then next else go k next added
  go n start start

/-- The facts that hold after one of two branches of an `if`, whose facts are `fs` and `gs`:
    a fact of `fs` joined with one of `gs`. -/
def joinAll (fs gs : List F) : List F := fs.filterMap fun f => gs.findSome? (join f ·)

/-- `joinAll`, looking for the facts of `gs` that join `f` only among those with its key
    (`key`). The compiled code uses it (`joinAll_eq_indexed`). -/
def joinAllIndexed (fs gs : List F) : List F :=
  let m := gs.foldl (fun (m : Std.HashMap UInt64 (Array F)) g =>
    m.insert (key g) ((m.getD (key g) #[]).push g)) ∅
  fs.filterMap fun f => (m.getD (key f) #[]).toList.findSome? (join f ·)

omit [DecidableEq T] in
/-- The index of `joinAllIndexed` gives, for the key `k`, the facts of `gs` with that key, in
    their order. -/
theorem index_getD (gs : List F) : ∀ (m : Std.HashMap UInt64 (Array F)) (k : UInt64),
    ((gs.foldl (fun (m : Std.HashMap UInt64 (Array F)) g =>
      m.insert (key g) ((m.getD (key g) #[]).push g)) m).getD k #[]).toList =
      (m.getD k #[]).toList ++ gs.filter (key · == k) := by
  induction gs with
  | nil => intro m k; simp
  | cons g gs ih =>
    intro m k
    rw [List.foldl_cons, ih, Std.HashMap.getD_insert]
    by_cases h : key g = k
    · subst h
      simp
    · simp [h]

omit [DecidableEq T] in
/-- A fact with another key doesn't join `f`: the first fact that joins is among those with
    its key. -/
theorem findSome_key (f : F) (gs : List F) :
    (gs.filter (key · == key f)).findSome? (join f ·) = gs.findSome? (join f ·) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    by_cases h : key g = key f
    · simp [h, List.findSome?_cons, ih]
    · have hj : join f g = none := by
        cases hj : join f g with
        | none => rfl
        | some _ => exact absurd (join_key hj).symm h
      simp [h, hj, ih]

omit [DecidableEq T] in
theorem joinAll_eq_indexed_at (fs gs : List F) : joinAll fs gs = joinAllIndexed fs gs := by
  simp only [joinAll, joinAllIndexed, index_getD, Std.HashMap.getD_empty, Array.toList_empty,
    List.nil_append, findSome_key]

/-- Each fact of `gs` under the number `tk` of each of its ends. -/
def endIndex (tk : T → UInt64) (gs : List F) : Std.HashMap UInt64 (Array F) :=
  gs.foldl (init := ∅) fun m g =>
    let a := tk (src g)
    let b := tk (dst g)
    let m := m.insert a ((m.getD a #[]).push g)
    if b == a then m else m.insert b ((m.getD b #[]).push g)

/-- The rounds of `reach`, with `forms t` the forms of the facts from the term `t`. -/
def reachGo (forms : T → List F) : Nat → List F → List F → List F
  | 0, known, _ => known
  | k + 1, known, fresh =>
    let next := (fresh.flatMap fun f => (forms (dst f)).filterMap (compose f ·)).foldl insert known
    let added := next.filter fun f => !known.any (implies · f)
    if added.isEmpty then next else reachGo forms k next added

/-- `reach`, looking for the forms of facts from `t` only among those with an end of the
    number of `t` (`termKey`). The compiled code uses it (`reach_eq_indexed`). -/
def reachIndexed (fs : List F) (s : T) : List F :=
  let tk := termKey (F := F) (V := V)
  let m := endIndex tk fs
  let forms t := (m.getD (tk t) #[]).toList.filterMap (orient · t)
  let start := (forms s).foldl insert []
  reachGo forms (2 * (fs.flatMap terms).eraseDups.length) start start

omit [DecidableEq T] in
/-- The index `endIndex` gives, for the number `k`, the facts of `gs` with an end of that
    number, in their order. -/
theorem endIndex_getD (tk : T → UInt64) (gs : List F) :
    ∀ (m : Std.HashMap UInt64 (Array F)) (k : UInt64),
    ((gs.foldl (fun m g =>
      let a := tk (src g)
      let b := tk (dst g)
      let m := m.insert a ((m.getD a #[]).push g)
      if b == a then m else m.insert b ((m.getD b #[]).push g)) m).getD k #[]).toList =
      (m.getD k #[]).toList ++ gs.filter (fun g => tk (src g) == k || tk (dst g) == k) := by
  induction gs with
  | nil => intro m k; simp
  | cons g gs ih =>
    intro m k
    rw [List.foldl_cons, ih]
    by_cases hb : tk (dst g) = tk (src g)
    · by_cases h : tk (src g) = k
      · subst h
        simp [hb]
      · simp [hb, h, Std.HashMap.getD_insert]
    · by_cases ha : tk (src g) = k
      · subst ha
        simp [hb, Std.HashMap.getD_insert, Ne.symm hb]
      · by_cases hk : tk (dst g) = k
        · subst hk
          simp [hb, ha, Std.HashMap.getD_insert]
        · simp [hb, ha, hk, Std.HashMap.getD_insert]

omit [DecidableEq T] in
/-- A fact without an end of the number of `t` has no form from `t`. -/
theorem filterMap_orient_key {tk : T → UInt64}
    (hk : ∀ {f : F} {t g}, orient f t = some g → tk t = tk (src f) ∨ tk t = tk (dst f)) (t : T)
    (gs : List F) :
    (gs.filter fun g => tk (src g) == tk t || tk (dst g) == tk t).filterMap (orient · t) =
      gs.filterMap (orient · t) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.filter_cons]
    split
    · simp only [List.filterMap_cons, ih]
    · rename_i h
      have ho : orient g t = none := by
        cases ho : orient g t with
        | none => rfl
        | some _ => rcases hk ho with e | e <;> simp [e] at h
      rw [ih]
      simp only [List.filterMap_cons, ho]

omit [DecidableEq T] in
/-- The rounds of `reach` are those of `reachGo` with the forms from `fs`. -/
theorem reach_go_eq (fs : List F) : ∀ (k : Nat) (known fresh : List F),
    reach.go fs k known fresh = reachGo (fun t => fs.filterMap (orient · t)) k known fresh := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro known fresh
    simp only [reach.go, reachGo, List.filterMap_filterMap, ih]

/-- `reach` and `reachIndexed` give the same facts. -/
theorem reach_eq_indexed_at (fs : List F) (s : T) : reach fs s = reachIndexed fs s := by
  have h : ∀ t, ((endIndex (termKey (F := F) (V := V)) fs).getD (termKey (F := F) (V := V) t)
      #[]).toList.filterMap (orient · t) = fs.filterMap (orient · t) := by
    intro t
    simp only [endIndex, endIndex_getD, Std.HashMap.getD_empty, Array.toList_empty,
      List.nil_append, filterMap_orient_key orient_key]
  simp only [reach, reachIndexed, reach_go_eq, h]

/-- The compiled code follows the chains with the index (`reachIndexed`). It comes before the
    uses of `reach`, so that they are compiled with it. -/
@[csimp] theorem reach_eq_indexed : @reach = @reachIndexed := by
  funext F T V _ _ fs s
  exact reach_eq_indexed_at fs s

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

/-- The chains of facts of `fs` from the terms `ts` (`reach`). A contradiction shows on a
    chain from a term of its cycle. -/
def chains (fs : List F) (ts : List T) : List F := ts.flatMap (reach fs)

/-- The facts `fs`, or the chains `rs` of their facts, contradict. -/
def contradict (fs rs : List F) : Bool := fs.any empty || rs.any empty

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
theorem reach_go_sound {fs : List F} (hfs : AllHold v fs) :
    ∀ (k : Nat) (known fresh : List F), AllHold v known → AllHold v fresh →
      AllHold v (reach.go fs k known fresh) := by
  intro k
  induction k with
  | zero => intro known _ hk _; exact hk
  | succ k ih =>
    intro known fresh hk hf
    -- the compositions of a fact of `fresh` with a fact of `fs`
    have hc : AllHold v (fresh.flatMap fun f => fs.filterMap fun g =>
        (orient g (dst f)).bind (compose f ·)) := by
      intro h hh
      obtain ⟨f, hf', hh⟩ := List.mem_flatMap.mp hh
      obtain ⟨g, hg, hfg⟩ := List.mem_filterMap.mp hh
      obtain ⟨g', hg', hc⟩ := Option.bind_eq_some_iff.mp hfg
      exact compose_sound hc (hf f hf') (orient_sound hg' (hfs g hg))
    have hn := foldl_insert_sound hk hc
    simp only [reach.go]
    split
    · exact hn
    · exact ih _ _ hn fun g hg => hn g (List.mem_filter.mp hg).1

theorem reach_sound {fs : List F} {s : T} (hfs : AllHold v fs) : AllHold v (reach fs s) := by
  have hs : AllHold v ((fs.filterMap (orient · s)).foldl insert []) :=
    foldl_insert_sound (fun _ h => nomatch h) fun f hf => by
      obtain ⟨g, hg, ho⟩ := List.mem_filterMap.mp hf
      exact orient_sound ho (hfs g hg)
  exact reach_go_sound hfs _ _ _ hs hs

theorem gives_sound {fs : List F} {q : F} (hfs : AllHold v fs) (h : gives fs q = true) :
    holds v q := by
  unfold gives at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact trivial_sound h
  · obtain ⟨f, hf, hfq⟩ := List.any_eq_true.mp h
    exact implies_sound hfq (reach_sound hfs f hf)

theorem chains_sound {fs : List F} {ts : List T} (hfs : AllHold v fs) :
    AllHold v (chains fs ts) := fun f hf => by
  obtain ⟨t, _, hf⟩ := List.mem_flatMap.mp hf
  exact reach_sound hfs f hf

omit [DecidableEq T] in
theorem contradict_sound {fs rs : List F} (hfs : AllHold v fs) (hrs : AllHold v rs)
    (h : contradict fs rs = true) : False := by
  unfold contradict at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨f, hf, he⟩ := List.any_eq_true.mp h
    exact empty_sound he (hfs f hf)
  · obtain ⟨f, hf, he⟩ := List.any_eq_true.mp h
    exact empty_sound he (hrs f hf)

end Sound

/-- The compiled code joins with the index (`joinAllIndexed`). -/
@[csimp] theorem joinAll_eq_indexed : @joinAll = @joinAllIndexed := by
  funext F T V _ fs gs
  exact joinAll_eq_indexed_at fs gs


end Relation

end Diva.AbsInt
