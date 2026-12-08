import Lemmas.QuarticSumEdges
import Lemmas.QuarticSumMinus
import Lemmas.QuarticSumMidFull
import Lemmas.QuarticSumMidDeleted
import Lemmas.QuarticSumPlus
namespace E7Spin12Sp1InstantonComplex
open QuarticSumBits
attribute [local irreducible] sectionSum val indices orbitTotal qBlock
theorem quartic_table_checksums : (indices.map (val false)).sum = 132731 ∧ (indices.map (val true)).sum = 128448 := by
  obtain ⟨f0,d0',f4,d4⟩ := edgeChecks
  constructor <;> rw [total_section]
  · exact five_parts false 0 15625 _ _ _ _ _ f0 minusChecks.1 midFull plusChecks.1 f4
  · exact five_parts true 0 15625 _ _ _ _ _ d0' minusChecks.2 midDeleted plusChecks.2 d4
/-- The remaining hypotheses concern representatives only; key coverage and multiplicities are certified. -/
theorem quartic_sum_of_tables (hf : ∀ p ∈ fullTable, qcRepRank false p.1 = p.2) (hd : ∀ p ∈ delTable, qcRepRank true p.1 = p.2) : orbitTotal false = 132731 ∧ orbitTotal true = 128448 :=
  ⟨assemble false 132731 (by decide) quartic_table_checksums.1 hf, assemble true 128448 (by decide) quartic_table_checksums.2 hd⟩
end E7Spin12Sp1InstantonComplex
