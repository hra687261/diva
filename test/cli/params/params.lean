import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letrec ⟨6, "mul"⟩ ⟨7, "a"⟩ (.lam ⟨8, "b"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.binop .ge (.var ⟨7, "a"⟩) (.int 0))) (.ite (.binop .le (.var ⟨8, "b"⟩) (.int 0)) (.int 0) (.binop .add (.var ⟨7, "a"⟩) (.app (.app (.var ⟨6, "mul"⟩) (.var ⟨7, "a"⟩)) (.binop .sub (.var ⟨8, "b"⟩) (.int 1))))))) (.letin ⟨12, "max"⟩ (.lam ⟨10, "a"⟩ (.lam ⟨11, "b"⟩ (.ite (.binop .lt (.var ⟨10, "a"⟩) (.var ⟨11, "b"⟩)) (.var ⟨11, "b"⟩) (.var ⟨10, "a"⟩)))) (.letin ⟨17, "max3"⟩ (.lam ⟨14, "a"⟩ (.lam ⟨15, "b"⟩ (.lam ⟨16, "c"⟩ (.app (.app (.var ⟨12, "max"⟩) (.app (.app (.var ⟨12, "max"⟩) (.var ⟨14, "a"⟩)) (.var ⟨15, "b"⟩))) (.var ⟨16, "c"⟩))))) (.letin ⟨21, "area"⟩ (.lam ⟨19, "w"⟩ (.lam ⟨20, "h"⟩ (.app (.app (.var ⟨6, "mul"⟩) (.app (.app (.var ⟨12, "max"⟩) (.var ⟨19, "w"⟩)) (.int 0))) (.var ⟨20, "h"⟩)))) (.app (.app (.var ⟨21, "area"⟩) (.app (.app (.app (.var ⟨17, "max3"⟩) (.int 1)) (.int 5)) (.int 2))) (.int 3))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨7, "a"⟩, { int := (.ofItv (.range (.fin 1) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨6, "mul"⟩, { int := (.ofItv (.range (.fin 0) .posInf)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨8, "b"⟩, { int := (.ofItv (.range (.fin 0) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨10, "a"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨10, "a"⟩, { int := (.ofItv (.range (.fin 1) (.fin 1))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨11, "b"⟩, { int := (.ofItv (.range (.fin 2) (.fin 2))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨11, "b"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨11, "b"⟩, { int := (.ofItv (.range (.fin 0) (.fin 0))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨14, "a"⟩, { int := (.ofItv (.range (.fin 1) (.fin 1))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨15, "b"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨16, "c"⟩, { int := (.ofItv (.range (.fin 2) (.fin 2))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨19, "w"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨20, "h"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
