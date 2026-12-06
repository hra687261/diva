import Diva.AbsInt.Framework
import Diva.AbsInt.SoundItv

/-! # Intervals as a `NumDomain` -/

namespace Diva.AbsInt

instance : NumDomain Itv where
  γ := Itv.mem
  top := Itv.top
  bot := Itv.bot
  leq := Itv.leq
  join := Itv.join
  meet := Itv.meet
  widen := Itv.widen
  const := Itv.singleton
  asConst := Itv.asConst
  add := Itv.add
  sub := Itv.sub
  mul := Itv.mul
  div := Itv.div
  mod := Itv.mod
  cmpLt := Itv.cmpLt
  cmpLe := Itv.cmpLe
  cmpEq := Itv.cmpEq
  assumeLt := Itv.assumeLt
  assumeLe := Itv.assumeLe
  -- an interval has no holes: `x ≠ y` narrows nothing
  assumeNe := fun a b => (a, b)
  top_sound := Itv.mem_top
  bot_sound := Itv.mem_bot
  leq_sound := Itv.mem_leq
  join_sound_l := Itv.mem_join_l
  join_sound_r := Itv.mem_join_r
  meet_sound := Itv.mem_meet
  widen_sound_l := Itv.mem_widen_l
  widen_sound_r := Itv.mem_widen_r
  const_sound := Itv.mem_singleton
  asConst_sound := Itv.asConst_sound
  add_sound := Itv.mem_add
  sub_sound := Itv.mem_sub
  mul_sound := Itv.mem_mul
  div_sound := Itv.mem_div
  mod_sound := Itv.mem_mod
  cmpLt_sound := Itv.cmpLt_sound
  cmpLe_sound := Itv.cmpLe_sound
  cmpEq_sound := Itv.cmpEq_sound
  assumeLt_sound := Itv.mem_assumeLt
  assumeLe_sound := Itv.mem_assumeLe
  assumeNe_sound := fun h1 h2 _ => ⟨h1, h2⟩

end Diva.AbsInt
