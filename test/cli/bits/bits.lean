import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨14, "f"⟩ (.lam ⟨0, "x"⟩ (.lam ⟨1, "k"⟩ (.letin ⟨2, "a"⟩ (.binop .band (.var ⟨0, "x"⟩) (.int 255)) (.letin ⟨3, "b"⟩ (.binop .shr (.var ⟨0, "x"⟩) (.var ⟨1, "k"⟩)) (.letin ⟨4, "c"⟩ (.binop .shl (.var ⟨0, "x"⟩) (.var ⟨1, "k"⟩)) (.letin ⟨5, "d"⟩ (.binop .bor (.var ⟨0, "x"⟩) (.int 7)) (.letin ⟨6, "e"⟩ (.binop .bxor (.var ⟨0, "x"⟩) (.var ⟨1, "k"⟩)) (.letin ⟨7, "g"⟩ (.binop .band (.binop .sub (.var ⟨0, "x"⟩) (.int 2000)) (.binop .sub (.var ⟨1, "k"⟩) (.int 8))) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨2, "a"⟩)) (.binop .le (.var ⟨2, "a"⟩) (.int 255)) (.bool false))) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨3, "b"⟩)) (.binop .le (.var ⟨3, "b"⟩) (.int 1000)) (.bool false))) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨4, "c"⟩)) (.binop .le (.var ⟨4, "c"⟩) (.int 8000)) (.bool false))) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int 7) (.var ⟨5, "d"⟩)) (.binop .le (.var ⟨5, "d"⟩) (.int 1023)) (.bool false))) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨6, "e"⟩)) (.binop .le (.var ⟨6, "e"⟩) (.int 1023)) (.bool false))) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.binop .sub (.int 0) (.int 2048)) (.var ⟨7, "g"⟩)) (.binop .le (.var ⟨7, "g"⟩) (.int 2047)) (.bool false))) (.binop .add (.binop .add (.binop .add (.binop .add (.binop .add (.var ⟨2, "a"⟩) (.var ⟨3, "b"⟩)) (.var ⟨4, "c"⟩)) (.var ⟨5, "d"⟩)) (.var ⟨6, "e"⟩)) (.var ⟨7, "g"⟩)))))))))))))))) (.binop .add (.app (.app (.var ⟨14, "f"⟩) (.binop .band (.int 5000) (.int 1000))) (.binop .band (.int 3) (.int 7))) (.binop .shr (.binop .sub (.int 0) (.int 9)) (.int 1))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "x"⟩, { int := (.ofItv (.range (.fin 0) (.fin 1000))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨1, "k"⟩, { int := (.ofItv (.range (.fin 0) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
