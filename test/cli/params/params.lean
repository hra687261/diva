import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letrec ⟨8, "mul"⟩ ⟨9, "a"⟩ (.lam ⟨10, "b"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.binop .ge (.var ⟨9, "a"⟩) (.int 0))) (.ite (.binop .le (.var ⟨10, "b"⟩) (.int 0)) (.int 0) (.binop .add (.var ⟨9, "a"⟩) (.app (.app (.var ⟨8, "mul"⟩) (.var ⟨9, "a"⟩)) (.binop .sub (.var ⟨10, "b"⟩) (.int 1))))))) (.letin ⟨14, "max"⟩ (.lam ⟨12, "a"⟩ (.lam ⟨13, "b"⟩ (.ite (.binop .lt (.var ⟨12, "a"⟩) (.var ⟨13, "b"⟩)) (.var ⟨13, "b"⟩) (.var ⟨12, "a"⟩)))) (.letin ⟨19, "max3"⟩ (.lam ⟨16, "a"⟩ (.lam ⟨17, "b"⟩ (.lam ⟨18, "c"⟩ (.app (.app (.var ⟨14, "max"⟩) (.app (.app (.var ⟨14, "max"⟩) (.var ⟨16, "a"⟩)) (.var ⟨17, "b"⟩))) (.var ⟨18, "c"⟩))))) (.letin ⟨23, "area"⟩ (.lam ⟨21, "w"⟩ (.lam ⟨22, "h"⟩ (.app (.app (.var ⟨8, "mul"⟩) (.app (.app (.var ⟨14, "max"⟩) (.var ⟨21, "w"⟩)) (.int 0))) (.var ⟨22, "h"⟩)))) (.app (.app (.var ⟨23, "area"⟩) (.app (.app (.app (.var ⟨19, "max3"⟩) (.int 1)) (.int 5)) (.int 2))) (.int 3))))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨9, "a"⟩, { int := (.ofItv (.range (.fin 1) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨8, "mul"⟩, { int := (.ofItv (.range (.fin 0) .posInf)), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨10, "b"⟩, { int := (.ofItv (.range (.fin 0) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨12, "a"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨12, "a"⟩, { int := (.ofItv (.range (.fin 1) (.fin 1))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨13, "b"⟩, { int := (.ofItv (.range (.fin 2) (.fin 2))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨13, "b"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨13, "b"⟩, { int := (.ofItv (.range (.fin 0) (.fin 0))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨16, "a"⟩, { int := (.ofItv (.range (.fin 1) (.fin 1))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨17, "b"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨18, "c"⟩, { int := (.ofItv (.range (.fin 2) (.fin 2))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨21, "w"⟩, { int := (.ofItv (.range (.fin 5) (.fin 5))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨22, "h"⟩, { int := (.ofItv (.range (.fin 3) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
