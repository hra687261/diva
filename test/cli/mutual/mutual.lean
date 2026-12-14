import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letand ⟨8, "even"⟩ ⟨10, "n"⟩ (.ite (.binop .eq (.var ⟨10, "n"⟩) (.int 0)) (.bool true) (.app (.var ⟨9, "odd"⟩) (.binop .sub (.var ⟨10, "n"⟩) (.int 1)))) (.letrec ⟨9, "odd"⟩ ⟨11, "n"⟩ (.ite (.binop .eq (.var ⟨11, "n"⟩) (.int 0)) (.bool false) (.app (.var ⟨8, "even"⟩) (.binop .sub (.var ⟨11, "n"⟩) (.int 1)))) (.app (.var ⟨8, "even"⟩) (.int 10))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨10, "n"⟩, { int := (.ofItv (.range (.fin 0) (.fin 10))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨8, "even"⟩, { int := (.ofItv .bot), tt := true, ff := true, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨11, "n"⟩, { int := (.ofItv (.range (.fin 0) (.fin 9))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨9, "odd"⟩, { int := (.ofItv .bot), tt := true, ff := true, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
