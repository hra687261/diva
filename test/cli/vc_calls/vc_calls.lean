import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨1, "double"⟩ (.lam ⟨0, "x"⟩ (.letin ⟨-2, "%requires"⟩ (.assert (.binop .ge (.var ⟨0, "x"⟩) (.int 0))) (.binop .add (.var ⟨0, "x"⟩) (.var ⟨0, "x"⟩)))) (.letin ⟨4, "quad"⟩ (.lam ⟨3, "x"⟩ (.letin ⟨-2, "%requires"⟩ (.assert (.binop .ge (.var ⟨3, "x"⟩) (.int 0))) (.app (.var ⟨1, "double"⟩) (.app (.var ⟨1, "double"⟩) (.var ⟨3, "x"⟩))))) (.letin ⟨8, "add"⟩ (.lam ⟨6, "x"⟩ (.lam ⟨7, "y"⟩ (.binop .add (.var ⟨6, "x"⟩) (.var ⟨7, "y"⟩)))) (.letin ⟨11, "add3"⟩ (.lam ⟨10, "x"⟩ (.app (.app (.var ⟨8, "add"⟩) (.app (.app (.var ⟨8, "add"⟩) (.var ⟨10, "x"⟩)) (.int 1))) (.int 2))) (.letrec ⟨13, "sum"⟩ ⟨14, "n"⟩ (.letin ⟨-2, "%requires"⟩ (.assert (.binop .ge (.var ⟨14, "n"⟩) (.int 0))) (.ite (.binop .le (.var ⟨14, "n"⟩) (.int 0)) (.int 0) (.binop .add (.var ⟨14, "n"⟩) (.app (.var ⟨13, "sum"⟩) (.binop .sub (.var ⟨14, "n"⟩) (.int 1)))))) (.app (.var ⟨4, "quad"⟩) (.app (.var ⟨11, "add3"⟩) (.app (.var ⟨13, "sum"⟩) (.int 4)))))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨0, "x"⟩, { int := (.ofItv (.range (.fin 4) .posInf)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨0, "x"⟩, { int := (.ofItv (.range (.fin 3) .posInf)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨3, "x"⟩, { int := (.ofItv (.range (.fin 3) .posInf)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨6, "x"⟩, { int := (.ofItv (.range (.fin 1) .posInf)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨6, "x"⟩, { int := (.ofItv (.range (.fin 0) .posInf)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨7, "y"⟩, { int := (.ofItv (.range (.fin 2) (.fin 2))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨7, "y"⟩, { int := (.ofItv (.range (.fin 1) (.fin 1))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨10, "x"⟩, { int := (.ofItv (.range (.fin 0) .posInf)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨14, "n"⟩, { int := (.ofItv (.range (.fin 0) (.fin 4))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨13, "sum"⟩, { int := (.ofItv (.range (.fin 0) .posInf)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
