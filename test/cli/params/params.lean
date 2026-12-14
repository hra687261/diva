import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letrec ⟨7, "mul"⟩ ⟨8, "a"⟩ (.lam ⟨9, "b"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.binop .ge (.var ⟨8, "a"⟩) (.int 0))) (.ite (.binop .le (.var ⟨9, "b"⟩) (.int 0)) (.int 0) (.binop .add (.var ⟨8, "a"⟩) (.app (.app (.var ⟨7, "mul"⟩) (.var ⟨8, "a"⟩)) (.binop .sub (.var ⟨9, "b"⟩) (.int 1))))))) (.letin ⟨13, "max"⟩ (.lam ⟨11, "a"⟩ (.lam ⟨12, "b"⟩ (.ite (.binop .lt (.var ⟨11, "a"⟩) (.var ⟨12, "b"⟩)) (.var ⟨12, "b"⟩) (.var ⟨11, "a"⟩)))) (.letin ⟨18, "max3"⟩ (.lam ⟨15, "a"⟩ (.lam ⟨16, "b"⟩ (.lam ⟨17, "c"⟩ (.app (.app (.var ⟨13, "max"⟩) (.app (.app (.var ⟨13, "max"⟩) (.var ⟨15, "a"⟩)) (.var ⟨16, "b"⟩))) (.var ⟨17, "c"⟩))))) (.letin ⟨22, "area"⟩ (.lam ⟨20, "w"⟩ (.lam ⟨21, "h"⟩ (.app (.app (.var ⟨7, "mul"⟩) (.app (.app (.var ⟨13, "max"⟩) (.var ⟨20, "w"⟩)) (.int 0))) (.var ⟨21, "h"⟩)))) (.app (.app (.var ⟨22, "area"⟩) (.app (.app (.app (.var ⟨18, "max3"⟩) (.int 1)) (.int 5)) (.int 2))) (.int 3))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨8, "a"⟩, { int := (.ofItv (.range (.fin 1) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨7, "mul"⟩, { int := (.ofItv (.range (.fin 0) .posInf)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨9, "b"⟩, { int := (.ofItv (.range (.fin 0) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨11, "a"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨11, "a"⟩, { int := (.ofItv (.range (.fin 1) (.fin 1))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨12, "b"⟩, { int := (.ofItv (.range (.fin 2) (.fin 2))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨12, "b"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨12, "b"⟩, { int := (.ofItv (.range (.fin 0) (.fin 0))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨15, "a"⟩, { int := (.ofItv (.range (.fin 1) (.fin 1))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨16, "b"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨17, "c"⟩, { int := (.ofItv (.range (.fin 2) (.fin 2))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨20, "w"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨21, "h"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
