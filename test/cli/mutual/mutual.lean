import Diva.AbsInt.ItvUnion
import Diva.AbsInt.MayFail

/-! Certificate written by `diva cert`. The theorem `program_safe` states that the
program never fails. `mayFail`, run by the kernel with the hints, checks it. -/

/-- The program. -/
def program : Diva.Expr :=
  (.letand ⟨0, "even"⟩ ⟨2, "n"⟩ (.ite (.binop .eq (.var ⟨2, "n"⟩) (.int 0)) (.bool true) (.app (.var ⟨1, "odd"⟩) (.binop .sub (.var ⟨2, "n"⟩) (.int 1)))) (.letrec ⟨1, "odd"⟩ ⟨3, "n"⟩ (.ite (.binop .eq (.var ⟨3, "n"⟩) (.int 0)) (.bool false) (.app (.var ⟨0, "even"⟩) (.binop .sub (.var ⟨3, "n"⟩) (.int 1)))) (.app (.var ⟨0, "even"⟩) (.int 10))))

/-- The hints of the analysis. The kernel checks them again. -/
def hints : Diva.AbsInt.Hints Diva.AbsInt.ItvUnion := [
  (.param ⟨2, "n"⟩, { int := ⟨(.range (.fin 0) (.fin 10)), [(9, 9)]⟩, tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨0, "even"⟩, { int := (.ofItv .bot), tt := true, ff := true, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.param ⟨3, "n"⟩, { int := ⟨(.range (.fin 0) (.fin 9)), [(8, 8)]⟩, tt := false, ff := false, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) }),
  (.result ⟨1, "odd"⟩, { int := (.ofItv .bot), tt := true, ff := true, unit := false, list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]

/-- The program never fails, whatever the starting store. -/
theorem program_safe {μ μ' : Diva.Store} {k : Diva.Err} :
    ¬ Diva.Eval [] μ program (.err k) μ' :=
  Diva.AbsInt.safe (H := hints) (rels := false) (by decide +kernel)
