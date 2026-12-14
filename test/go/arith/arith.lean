import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨9, "abs"⟩ (.lam ⟨7, "x"⟩ (.ite (.binop .lt (.var ⟨7, "x"⟩) (.int 0)) (.letin ⟨4, "%r"⟩ (.binop .sub (.int 0) (.var ⟨7, "x"⟩)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨7, "x"⟩))) (.letin ⟨12, "clamp"⟩ (.lam ⟨10, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨10, "x"⟩) (.int 2)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-32768)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 32767)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letin ⟨13, "a"⟩ (.app (.var ⟨9, "abs"⟩) (.int (-7))) (.letin ⟨16, "b"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.binop .mod (.var ⟨13, "a"⟩) (.int 3)) (.letin ⟨4, "%r"⟩ (.binop .div (.var ⟨13, "a"⟩) (.int 2)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨17, "ok"⟩ (.ite (.binop .gt (.var ⟨13, "a"⟩) (.var ⟨16, "b"⟩)) (.ite (.binop .eq (.var ⟨16, "b"⟩) (.int 0)) (.bool false) (.bool true)) (.bool false)) (.letin ⟨19, "r"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.int 10) (.var ⟨16, "b"⟩)) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨21, "%k"⟩ (.lam ⟨20, "r"⟩ (.var ⟨20, "r"⟩)) (.ite (.var ⟨17, "ok"⟩) (.letin ⟨23, "r"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨19, "r"⟩) (.app (.var ⟨12, "clamp"⟩) (.int (-5)))) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨21, "%k"⟩) (.var ⟨23, "r"⟩))) (.app (.var ⟨21, "%k"⟩) (.var ⟨19, "r"⟩))))))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨7, "x"⟩, { int := (.ofItv (.range (.fin (-7)) (.fin (-7)))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨10, "x"⟩, { int := (.ofItv (.range (.fin (-5)) (.fin (-5)))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨20, "r"⟩, { int := (.ofItv (.range (.fin 4) (.fin 4))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
