import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letand ⟨7, "even"⟩ ⟨9, "n"⟩ (.ite (.binop .eq (.var ⟨9, "n"⟩) (.int 0)) (.bool true) (.app (.var ⟨8, "odd"⟩) (.binop .sub (.var ⟨9, "n"⟩) (.int 1)))) (.letrec ⟨8, "odd"⟩ ⟨10, "n"⟩ (.ite (.binop .eq (.var ⟨10, "n"⟩) (.int 0)) (.bool false) (.app (.var ⟨7, "even"⟩) (.binop .sub (.var ⟨10, "n"⟩) (.int 1)))) (.app (.var ⟨7, "even"⟩) (.int 10))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨9, "n"⟩, { int := (.ofItv (.range (.fin 0) (.fin 10))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨7, "even"⟩, { int := (.ofItv .bot), tt := true, ff := true, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨10, "n"⟩, { int := (.ofItv (.range (.fin 0) (.fin 9))), tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨8, "odd"⟩, { int := (.ofItv .bot), tt := true, ff := true, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (by decide +kernel)
