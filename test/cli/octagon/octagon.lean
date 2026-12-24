import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨2, "f"⟩ (.lam ⟨0, "i"⟩ (.letin ⟨1, "j"⟩ (.binop .sub (.int 10) (.var ⟨0, "i"⟩)) (.ite (.binop .le (.var ⟨0, "i"⟩) (.int 10)) (.binop .div (.int 100) (.binop .add (.var ⟨1, "j"⟩) (.int 1))) (.int 0)))) (.letin ⟨5, "g"⟩ (.lam ⟨3, "x"⟩ (.lam ⟨4, "y"⟩ (.ite (.ite (.binop .le (.binop .add (.var ⟨3, "x"⟩) (.var ⟨4, "y"⟩)) (.int 10)) (.binop .ge (.var ⟨4, "y"⟩) (.int 5)) (.bool false)) (.binop .div (.int 100) (.binop .sub (.int 6) (.var ⟨3, "x"⟩))) (.int 0)))) (.letrec ⟨6, "loop"⟩ ⟨7, "i"⟩ (.ite (.binop .le (.var ⟨7, "i"⟩) (.int 20)) (.letin ⟨8, "_"⟩ (.app (.var ⟨2, "f"⟩) (.var ⟨7, "i"⟩)) (.letin ⟨9, "_"⟩ (.app (.app (.var ⟨5, "g"⟩) (.var ⟨7, "i"⟩)) (.binop .sub (.int 20) (.var ⟨7, "i"⟩))) (.app (.var ⟨6, "loop"⟩) (.binop .add (.var ⟨7, "i"⟩) (.int 1))))) .unit) (.app (.var ⟨6, "loop"⟩) (.int 0)))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "i"⟩, { int := (.ofItv (.range (.fin 0) (.fin 20))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨3, "x"⟩, { int := (.ofItv (.range (.fin 0) (.fin 20))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨4, "y"⟩, { int := (.ofItv (.range (.fin 0) (.fin 20))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨7, "i"⟩, { int := (.ofItv (.range (.fin 0) (.fin 21))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨6, "loop"⟩, { int := (.ofItv .bot), tt := false, ff := false, unit := true, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := true) (by decide +kernel)
