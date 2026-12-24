import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨2, "abs"⟩ (.lam ⟨0, "x"⟩ (.ite (.binop .lt (.var ⟨0, "x"⟩) (.int 0)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.int 0) (.var ⟨0, "x"⟩)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨0, "x"⟩))) (.letin ⟨5, "clamp"⟩ (.lam ⟨3, "x"⟩ (.letin ⟨-5, "%r"⟩ (.binop .mul (.var ⟨3, "x"⟩) (.int 2)) (.letin ⟨4, "_"⟩ (.assert (.ite (.binop .le (.int (-32768)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 32767)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letin ⟨6, "a"⟩ (.app (.var ⟨2, "abs"⟩) (.int (-7))) (.letin ⟨9, "b"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.binop .mod (.var ⟨6, "a"⟩) (.int 3)) (.letin ⟨-5, "%r"⟩ (.binop .div (.var ⟨6, "a"⟩) (.int 2)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨10, "ok"⟩ (.ite (.binop .gt (.var ⟨6, "a"⟩) (.var ⟨9, "b"⟩)) (.ite (.binop .eq (.var ⟨9, "b"⟩) (.int 0)) (.bool false) (.bool true)) (.bool false)) (.letin ⟨12, "r"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.int 10) (.var ⟨9, "b"⟩)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨14, "%k"⟩ (.lam ⟨13, "r"⟩ (.var ⟨13, "r"⟩)) (.ite (.var ⟨10, "ok"⟩) (.letin ⟨16, "r"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨12, "r"⟩) (.app (.var ⟨5, "clamp"⟩) (.int (-5)))) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨14, "%k"⟩) (.var ⟨16, "r"⟩))) (.app (.var ⟨14, "%k"⟩) (.var ⟨12, "r"⟩))))))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "x"⟩, { int := (.ofItv (.range (.fin (-7)) (.fin (-7)))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨3, "x"⟩, { int := (.ofItv (.range (.fin (-5)) (.fin (-5)))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨13, "r"⟩, { int := (.ofItv (.range (.fin 4) (.fin 4))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
