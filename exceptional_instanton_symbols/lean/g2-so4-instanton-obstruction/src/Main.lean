import Lemmas.Brackets
import Lemmas.FormDimensions
import Lemmas.WedgeRanks
import Lemmas.FirstRanks
import Lemmas.SymbolComplex
import Lemmas.Model

namespace G2So4InstantonObstruction

theorem main_theorem :
    (∀ r c : Fin 8,
      matComm 0 1 r c = 2 * so4Entry 2 r c ∧
      matComm 1 2 r c = 2 * so4Entry 0 r c ∧
      matComm 2 0 r c = 2 * so4Entry 1 r c ∧
      matComm 3 4 r c = 2 * so4Entry 5 r c ∧
      matComm 4 5 r c = 2 * so4Entry 3 r c ∧
      matComm 5 3 r c = 2 * so4Entry 4 r c) ∧
    (∀ i : Fin 3, ∀ j : Fin 3, ∀ r c : Fin 8,
      matComm ⟨i.val, by omega⟩ ⟨3 + j.val, by omega⟩ r c = 0) ∧
    Module.finrank ℝ so4Subspace = 6 ∧
    Module.finrank ℝ Q2 = 22 ∧
    Module.finrank ℝ W3 = 40 ∧
    Module.finrank ℝ Q3 = 16 ∧
    (stdBasis 0 ≠ 0 ∧
      Module.finrank ℝ (LinearMap.range (d1 (stdBasis 0))) = 7 ∧
      Module.finrank ℝ (LinearMap.ker (d2 (stdBasis 0))) = 7 ∧
      LinearMap.ker (d2 (stdBasis 0)) = LinearMap.range (d1 (stdBasis 0))) ∧
    (stdBasis 4 ≠ 0 ∧
      Module.finrank ℝ (LinearMap.range (d1 (stdBasis 4))) = 7 ∧
      Module.finrank ℝ (LinearMap.ker (d2 (stdBasis 4))) = 8 ∧
      LinearMap.ker (d2 (stdBasis 4)) ≠ LinearMap.range (d1 (stdBasis 4))) ∧
    ¬ (∃ c : ℝ, 0 < c ∧ ∀ (ξ : V) (ω : Q2),
      ω ∈ (LinearMap.range (d1 ξ))ᗮ →
      c * ‖ξ‖ ^ 2 * ‖ω‖ ^ 2 ≤ @inner ℝ Q2 _ (L2 ξ ω) ω) := by
  obtain ⟨hK,hQ2,hF3⟩ := formDimensions
  obtain ⟨hW,hJ0,hJ4⟩ := wedgeRanks
  obtain ⟨h10,h14⟩ := firstRanks
  have hQ3 : Module.finrank ℝ Q3 = 16 := by
    change Module.finrank ℝ W3ᗮ = 16
    have := W3.finrank_add_finrank_orthogonal
    omega
  have hk0 : Module.finrank ℝ (LinearMap.ker (d2 (stdBasis 0))) = 7 := by
    have := rankTransfer (stdBasis 0)
    have := (d2 (stdBasis 0)).finrank_range_add_finrank_ker
    omega
  have hk4 : Module.finrank ℝ (LinearMap.ker (d2 (stdBasis 4))) = 8 := by
    have := rankTransfer (stdBasis 4)
    have := (d2 (stdBasis 4)).finrank_range_add_finrank_ker
    omega
  have e0 := Submodule.eq_of_le_of_finrank_le (symbolComplex (stdBasis 0)) (by omega)
  have e4 : LinearMap.ker (d2 (stdBasis 4)) ≠ LinearMap.range (d1 (stdBasis 4)) := by
    intro h
    rw [h, h14] at hk4
    contradiction
  refine ⟨brackets.1, brackets.2, hK, hQ2, hW, hQ3, ⟨stdBasis_ne_zero 0,h10,hk0,e0.symm⟩, ⟨stdBasis_ne_zero 4,h14,hk4,e4⟩, ?_⟩
  rintro ⟨c,hc,gap⟩
  let U := LinearMap.range (d1 (stdBasis 4))
  let Z := LinearMap.ker (d2 (stdBasis 4))
  have hd : Module.finrank ℝ ↥(Uᗮ ⊓ Z) = 1 :=
    Submodule.finrank_add_inf_finrank_orthogonal' (symbolComplex (stdBasis 4)) (by omega)
  have hn : Uᗮ ⊓ Z ≠ ⊥ := by
    intro h
    rw [h] at hd
    simp at hd
  obtain ⟨ω,hω,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have kill : d2 (stdBasis 4) ω = 0 := hω.2
  have bound := gap (stdBasis 4) ω hω.1
  have vanish : L2 (stdBasis 4) ω = 0 := by simp [L2,kill]
  rw [vanish, inner_zero_left] at bound
  have hξ := norm_pos_iff.mpr (stdBasis_ne_zero 4)
  have hω' := norm_pos_iff.mpr hne
  exact (not_lt_of_ge bound) (by positivity)

end G2So4InstantonObstruction
