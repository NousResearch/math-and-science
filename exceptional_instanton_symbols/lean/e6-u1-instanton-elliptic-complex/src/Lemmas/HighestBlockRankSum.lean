import Lemmas.HighestDeletedRowsSpan
import Lemmas.HighestMiddleDefects
namespace E6InstantonComplex
open HB
/-- The nonzero deletion losses come only from the three middle integer row spaces. -/
theorem highestBlockRankSum : ∑ j : Fin 7, Module.finrank ℂ (highestBlock j).range = 1299 := by
 apply of_defects; intro j hj; by_cases hlo : j.val < 2
 · have hb : defect j = ⊥ := by
     apply le_antisymm _ bot_le; apply Submodule.span_le.mpr; rintro _ ⟨u,rfl⟩
     exact (Submodule.Quotient.mk_eq_zero _).mpr (low_rows_span j hlo u)
   have he : ∀ k:Fin 7, k.val<2 → expected k=0 := by decide
   rw [hb,he j hlo]; exact finrank_bot ℂ _
 · exact middle_defects j (by omega) hj
end E6InstantonComplex
