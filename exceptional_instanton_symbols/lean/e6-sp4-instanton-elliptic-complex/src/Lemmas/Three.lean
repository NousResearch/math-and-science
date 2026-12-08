import Lemmas.ThreeFinish
import Lemmas.ThreeFull
import Lemmas.ThreeDel
namespace E6Sp4InstantonComplex
open ThreeRow
theorem three_ranks : Module.finrank ℂ C3a = 1470 ∧ Module.finrank ℂ (C3a.map erase) = 1434 := by
  exact ⟨(rank_from_checks false full_checks).trans (by decide), (rank_from_checks true del_checks).trans (by decide)⟩
end E6Sp4InstantonComplex
