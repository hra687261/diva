import Diva.AbsInt.IUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letin ⟨8, "dec"⟩ (.lam ⟨6, "n"⟩ (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨6, "n"⟩) (.int 1)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letand ⟨9, "even"⟩ ⟨11, "n"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.binop .ge (.var ⟨11, "n"⟩) (.int 0))) (.ite (.binop .eq (.var ⟨11, "n"⟩) (.int 0)) (.int 1) (.app (.var ⟨10, "odd"⟩) (.app (.var ⟨8, "dec"⟩) (.var ⟨11, "n"⟩))))) (.letrec ⟨10, "odd"⟩ ⟨13, "n"⟩ (.letin ⟨1, "%requires"⟩ (.assert (.binop .ge (.var ⟨13, "n"⟩) (.int 0))) (.ite (.binop .eq (.var ⟨13, "n"⟩) (.int 0)) (.int 0) (.app (.var ⟨9, "even"⟩) (.app (.var ⟨8, "dec"⟩) (.var ⟨13, "n"⟩))))) (.app (.var ⟨9, "even"⟩) (.int 4)))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.IUnion := [
  (.param ⟨6, "n"⟩, { int := (.ofItv (.range (.fin 1) (.fin 4))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨11, "n"⟩, { int := (.ofItv (.range (.fin 0) (.fin 4))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨9, "even"⟩, { int := (.ofItv (.range .negInf (.fin 1))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨13, "n"⟩, { int := (.ofItv (.range (.fin 0) (.fin 3))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨10, "odd"⟩, { int := (.ofItv (.range .negInf (.fin 1))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
