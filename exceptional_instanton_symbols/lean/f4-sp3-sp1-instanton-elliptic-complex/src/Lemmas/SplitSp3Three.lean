import Lemmas.SplitSuccRows
import Lemmas.SplitSp3WedgeIndependent
namespace F4Sp3Sp1InstantonComplex
theorem split_sp3_three : Module.finrank ℂ (csucc (k:=2) C2s) = 588 := by
  rw [C2s,csucc_span_rows]
  change Module.finrank ℂ (Submodule.span ℂ (Set.range sp3WedgeRow)) = 588
  calc _ = Fintype.card (Fin 28 × Fin 21) := finrank_span_eq_card sp3_wedge_independent
       _ = 588 := by rw [Fintype.card_prod, Fintype.card_fin,Fintype.card_fin]
end F4Sp3Sp1InstantonComplex
