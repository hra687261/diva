import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨3, "tail_length"⟩ (.lam ⟨0, "x"⟩ (.matchList (.cons (.var ⟨0, "x"⟩) (.cons (.int 2) .nil)) (.int 0) ⟨1, "_"⟩ ⟨2, "t"⟩ (.listLen (.var ⟨2, "t"⟩)))) (.letin ⟨11, "count2"⟩ (.lam ⟨5, "x"⟩ (.letin ⟨6, "l"⟩ (.cons (.var ⟨5, "x"⟩) (.cons (.var ⟨5, "x"⟩) .nil)) (.matchList (.var ⟨6, "l"⟩) (.int 0) ⟨7, "_"⟩ ⟨8, "t"⟩ (.matchList (.var ⟨8, "t"⟩) (.int 1) ⟨9, "_"⟩ ⟨10, "_"⟩ (.int 2))))) (.letin ⟨16, "empty"⟩ (.lam ⟨13, "x"⟩ (.matchList .nil (.var ⟨13, "x"⟩) ⟨14, "_"⟩ ⟨15, "_"⟩ (.int 0))) (.binop .add (.binop .add (.app (.var ⟨3, "tail_length"⟩) (.int 1)) (.app (.var ⟨11, "count2"⟩) (.int 2))) (.app (.var ⟨16, "empty"⟩) (.int 3))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "x"⟩, { int := (.ofItv (.range (.fin 1) (.fin 1))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨5, "x"⟩, { int := (.ofItv (.range (.fin 2) (.fin 2))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨13, "x"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
