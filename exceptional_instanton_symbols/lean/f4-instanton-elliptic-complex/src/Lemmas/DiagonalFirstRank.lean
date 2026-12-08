import Lemmas.OrbitModel
import Lemmas.DiagonalSectorDisjoint
import Lemmas.RawFirstWedgeRank
namespace F4InstantonComplex
theorem diagonal_first_rank (s t : ℝ) (h : diagV s t ≠ 0) : Module.finrank ℝ (LinearMap.range (d1 (diagV s t))) = 25 := by
  let ξ := diagV s t
  have hz (i : Fin 26) (hi : 2 ≤ i.val) : ξ i = 0 := by
    have h0 : i ≠ 0 := by intro e; subst i; contradiction
    have h1 : i ≠ 1 := by intro e; subst i; contradiction
    simp [ξ,diagV,eVec,h0,h1]
  have ke : LinearMap.ker (d1 ξ) = LinearMap.ker (wedge1 (k:=1) ξ) := by
    ext w
    change Q2.orthogonalProjectionOnto (wedge1 ξ w) = 0 ↔ wedge1 ξ w = 0
    constructor
    · intro hw
      apply diagonal_sector_disjoint _ _ (by simpa [Q2] using Q2.orthogonalProjectionOnto_eq_zero_iff.mp hw)
      intro p hp
      change (∑ j : Fin 2, (-1 : ℝ)^j.val * ξ (p.val j) * w ⟨p.val ∘ j.succAbove, _⟩) = 0
      apply Finset.sum_eq_zero; intro j _
      have hn := p.property.monotone (Fin.zero_le j)
      have he := hz (p.val j) (by change (p.val 0).val ≤ (p.val j).val at hn; omega)
      simp [he]
    · intro hw; rw [hw,map_zero]
  have h1 := (d1 ξ).finrank_range_add_finrank_ker
  have h2 := (wedge1 (k:=1) ξ).finrank_range_add_finrank_ker
  rw [ke] at h1; rw [raw_first_wedge_rank ξ h] at h2
  change Module.finrank ℝ (LinearMap.range (d1 ξ)) = 25
  omega
end F4InstantonComplex
