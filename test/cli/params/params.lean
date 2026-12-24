import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letrec ⟨0, "mul"⟩ ⟨1, "a"⟩ (.lam ⟨2, "b"⟩ (.letin ⟨-2, "%requires"⟩ (.assert (.binop .ge (.var ⟨1, "a"⟩) (.int 0))) (.ite (.binop .le (.var ⟨2, "b"⟩) (.int 0)) (.int 0) (.binop .add (.var ⟨1, "a"⟩) (.app (.app (.var ⟨0, "mul"⟩) (.var ⟨1, "a"⟩)) (.binop .sub (.var ⟨2, "b"⟩) (.int 1))))))) (.letin ⟨6, "max"⟩ (.lam ⟨4, "a"⟩ (.lam ⟨5, "b"⟩ (.ite (.binop .lt (.var ⟨4, "a"⟩) (.var ⟨5, "b"⟩)) (.var ⟨5, "b"⟩) (.var ⟨4, "a"⟩)))) (.letin ⟨11, "max3"⟩ (.lam ⟨8, "a"⟩ (.lam ⟨9, "b"⟩ (.lam ⟨10, "c"⟩ (.app (.app (.var ⟨6, "max"⟩) (.app (.app (.var ⟨6, "max"⟩) (.var ⟨8, "a"⟩)) (.var ⟨9, "b"⟩))) (.var ⟨10, "c"⟩))))) (.letin ⟨15, "area"⟩ (.lam ⟨13, "w"⟩ (.lam ⟨14, "h"⟩ (.app (.app (.var ⟨0, "mul"⟩) (.app (.app (.var ⟨6, "max"⟩) (.var ⟨13, "w"⟩)) (.int 0))) (.var ⟨14, "h"⟩)))) (.app (.app (.var ⟨15, "area"⟩) (.app (.app (.app (.var ⟨11, "max3"⟩) (.int 1)) (.int 5)) (.int 2))) (.int 3))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨1, "a"⟩, { int := (.ofItv (.range (.fin 1) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨0, "mul"⟩, { int := (.ofItv (.range (.fin 0) .posInf)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨2, "b"⟩, { int := (.ofItv (.range (.fin 0) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨4, "a"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨4, "a"⟩, { int := (.ofItv (.range (.fin 1) (.fin 1))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨5, "b"⟩, { int := (.ofItv (.range (.fin 2) (.fin 2))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨5, "b"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨5, "b"⟩, { int := (.ofItv (.range (.fin 0) (.fin 0))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨8, "a"⟩, { int := (.ofItv (.range (.fin 1) (.fin 1))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨9, "b"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨10, "c"⟩, { int := (.ofItv (.range (.fin 2) (.fin 2))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨13, "w"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨14, "h"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
