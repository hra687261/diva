import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨4, "shift"⟩ (.lam ⟨0, "x"⟩ (.ite (.ite (.binop .lt (.int (-100)) (.var ⟨0, "x"⟩)) (.ite (.binop .lt (.var ⟨0, "x"⟩) (.int 100)) (.binop .ne (.var ⟨0, "x"⟩) (.int 0)) (.bool false)) (.bool false)) (.letin ⟨-5, "%r"⟩ (.binop .div (.int 100) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨0, "x"⟩) (.int 1)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.int 1)) (.letin ⟨2, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letin ⟨3, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.int 0))) (.letin ⟨8, "flip"⟩ (.lam ⟨5, "x"⟩ (.ite (.ite (.binop .lt (.int (-100)) (.var ⟨5, "x"⟩)) (.ite (.binop .lt (.var ⟨5, "x"⟩) (.int 100)) (.binop .ne (.var ⟨5, "x"⟩) (.int 0)) (.bool false)) (.bool false)) (.letin ⟨-5, "%r"⟩ (.binop .div (.int 100) (.letin ⟨-5, "%r"⟩ (.binop .sub (.int 0) (.var ⟨5, "x"⟩)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.int 0))) (.letin ⟨12, "bad_shift"⟩ (.lam ⟨9, "x"⟩ (.ite (.ite (.binop .lt (.int (-100)) (.var ⟨9, "x"⟩)) (.ite (.binop .lt (.var ⟨9, "x"⟩) (.int 100)) (.binop .ne (.var ⟨9, "x"⟩) (.int 0)) (.bool false)) (.bool false)) (.letin ⟨-5, "%r"⟩ (.binop .div (.int 100) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨9, "x"⟩) (.int 1)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.int 0))) (.letin ⟨13, "%t2"⟩ (.app (.var ⟨8, "flip"⟩) (.int 5)) (.letin ⟨14, "%t1"⟩ (.app (.var ⟨4, "shift"⟩) (.int 5)) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨14, "%t1"⟩) (.var ⟨13, "%t2"⟩)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "x"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨5, "x"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨9, "x"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
