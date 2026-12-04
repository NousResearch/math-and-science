import Lemmas.WedgeComplex
import Lemmas.FormDimensions
import Lemmas.OrbitModel
namespace F4InstantonComplex
theorem forward_exact (ξ : V) (hn : ξ ≠ 0) (hf : fiberFacts ξ) (hd : Module.finrank ℝ Q2 = 273) : LinearMap.ker (d0 ξ) = ⊥ ∧ LinearMap.ker (d1 ξ) = LinearMap.range (d0 ξ) ∧ LinearMap.ker (d2 ξ) = LinearMap.range (d1 ξ) := by
  obtain ⟨hc0,hc1,hk⟩ := symbol_complex ξ
  have hk0 := hk hn
  obtain ⟨hr1,hr2,_⟩ := hf.1 hn
  have e0 := (d0 ξ).finrank_range_add_finrank_ker
  have e1 := (d1 ξ).finrank_range_add_finrank_ker
  have e2 := (d2 ξ).finrank_range_add_finrank_ker
  rw [hk0, form_dimensions] at e0
  simp at e0
  rw [hr1, form_dimensions] at e1
  norm_num at e1
  rw [hr2, hd] at e2
  refine ⟨hk0, Eq.symm (Submodule.eq_of_le_of_finrank_le (LinearMap.range_le_ker_iff.mpr hc0) ?_), Eq.symm (Submodule.eq_of_le_of_finrank_le (LinearMap.range_le_ker_iff.mpr hc1) ?_)⟩ <;> omega
end F4InstantonComplex
