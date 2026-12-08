import Lemmas.Q4CertMatrix
namespace E6Sp4InstantonComplex
attribute [local irreducible] q4Weights q4Block q4Space q4Matrix
set_option maxRecDepth 8192
theorem q4_matrix_total (d : Bool) : Module.finrank ℂ (q4Space d) = ∑ w ∈ q4Weights, (q4Matrix d w).rank := by rw [q4_profile_sum]; exact Finset.sum_congr rfl (fun w _ => q4_block_matrix_rank d w)
end E6Sp4InstantonComplex
