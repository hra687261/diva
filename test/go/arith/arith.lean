import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨8, "abs"⟩ (.lam ⟨6, "x"⟩ (.ite (.binop .lt (.var ⟨6, "x"⟩) (.int 0)) (.letin ⟨4, "%r"⟩ (.binop .sub (.int 0) (.var ⟨6, "x"⟩)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨6, "x"⟩))) (.letin ⟨11, "clamp"⟩ (.lam ⟨9, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨9, "x"⟩) (.int 2)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-32768)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 32767)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letin ⟨12, "a"⟩ (.app (.var ⟨8, "abs"⟩) (.int (-7))) (.letin ⟨15, "b"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.binop .mod (.var ⟨12, "a"⟩) (.int 3)) (.letin ⟨4, "%r"⟩ (.binop .div (.var ⟨12, "a"⟩) (.int 2)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨16, "ok"⟩ (.ite (.binop .gt (.var ⟨12, "a"⟩) (.var ⟨15, "b"⟩)) (.ite (.binop .eq (.var ⟨15, "b"⟩) (.int 0)) (.bool false) (.bool true)) (.bool false)) (.letin ⟨18, "r"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.int 10) (.var ⟨15, "b"⟩)) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨20, "%k"⟩ (.lam ⟨19, "r"⟩ (.var ⟨19, "r"⟩)) (.ite (.var ⟨16, "ok"⟩) (.letin ⟨22, "r"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨18, "r"⟩) (.app (.var ⟨11, "clamp"⟩) (.int (-5)))) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨20, "%k"⟩) (.var ⟨22, "r"⟩))) (.app (.var ⟨20, "%k"⟩) (.var ⟨18, "r"⟩))))))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨6, "x"⟩, { int := (.ofItv (.range (.fin (-7)) (.fin (-7)))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨9, "x"⟩, { int := (.ofItv (.range (.fin (-5)) (.fin (-5)))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨19, "r"⟩, { int := (.ofItv (.range (.fin 4) (.fin 4))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
