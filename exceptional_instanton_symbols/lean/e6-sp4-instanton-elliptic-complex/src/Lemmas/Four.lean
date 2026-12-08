import Lemmas.Q4CertFullSum
import Lemmas.Q4CertDeletedSum
namespace E6Sp4InstantonComplex
set_option maxRecDepth 8192
attribute [local irreducible] q4Weights q4Matrix
theorem four_ranks : Module.finrank ℂ C4a = 28638 ∧ Module.finrank ℂ (C4a.map erase) = 27204 := by
  change Module.finrank ℂ (q4Space false) = 28638 ∧ Module.finrank ℂ (q4Space true) = 27204
  rw [q4_matrix_total,q4_matrix_total]; exact ⟨q4_full_matrix_sum,q4_deleted_matrix_sum⟩
end E6Sp4InstantonComplex
