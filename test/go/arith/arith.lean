import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨10, "abs"⟩ (.lam ⟨8, "x"⟩ (.ite (.binop .lt (.var ⟨8, "x"⟩) (.int 0)) (.letin ⟨4, "%r"⟩ (.binop .sub (.int 0) (.var ⟨8, "x"⟩)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨8, "x"⟩))) (.letin ⟨13, "clamp"⟩ (.lam ⟨11, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨11, "x"⟩) (.int 2)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-32768)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 32767)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letin ⟨14, "a"⟩ (.app (.var ⟨10, "abs"⟩) (.int (-7))) (.letin ⟨17, "b"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.binop .mod (.var ⟨14, "a"⟩) (.int 3)) (.letin ⟨4, "%r"⟩ (.binop .div (.var ⟨14, "a"⟩) (.int 2)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨18, "ok"⟩ (.ite (.binop .gt (.var ⟨14, "a"⟩) (.var ⟨17, "b"⟩)) (.ite (.binop .eq (.var ⟨17, "b"⟩) (.int 0)) (.bool false) (.bool true)) (.bool false)) (.letin ⟨20, "r"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.int 10) (.var ⟨17, "b"⟩)) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨22, "%k"⟩ (.lam ⟨21, "r"⟩ (.var ⟨21, "r"⟩)) (.ite (.var ⟨18, "ok"⟩) (.letin ⟨24, "r"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨20, "r"⟩) (.app (.var ⟨13, "clamp"⟩) (.int (-5)))) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨22, "%k"⟩) (.var ⟨24, "r"⟩))) (.app (.var ⟨22, "%k"⟩) (.var ⟨20, "r"⟩))))))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨8, "x"⟩, { int := (.ofItv (.range (.fin (-7)) (.fin (-7)))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨11, "x"⟩, { int := (.ofItv (.range (.fin (-5)) (.fin (-5)))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨21, "r"⟩, { int := (.ofItv (.range (.fin 4) (.fin 4))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
