import Lemmas.PairShuffle
import Lemmas.AltCoordinates
namespace CartanClassicalInstantonSymbols
theorem universalFromMinors {ι : Type*} [Fintype ι] (K : Submodule ℝ (Alt ι 2)) : (∀ ξ : ι → ℝ, ξ ≠ 0 → ExactAt1 K ξ) ↔ ∀ ξ η : ι → ℝ, wedge1 ξ (covec η) ∈ K → wedge1 ξ (covec η) = 0 := by
  classical
  constructor
  · intro h ξ η hm
    by_cases hz : ξ = 0
    · subst ξ
      ext v
      simp [wedge_pair_apply]
    · obtain ⟨c,hc⟩ := h ξ hz (covec η) hm
      rw [hc, map_smul]
      suffices hh : wedge1 ξ (covec ξ) = 0 by rw [hh, smul_zero]
      ext v
      rw [wedge_pair_apply, mul_comm (dotProduct ξ (v 0)), sub_self]
      rfl
  · intro h ξ hξ ω hω
    obtain ⟨η,rfl⟩ := covec_surjective ω
    have hz := h ξ η hω
    obtain ⟨p,hp⟩ : ∃ p, ξ p ≠ 0 := Function.ne_iff.mp hξ
    have H (j : ι) : ξ p * η j - ξ j * η p = 0 := by
      have he := DFunLike.congr_fun hz ![Pi.single p (1:ℝ),Pi.single j (1:ℝ)]
      simpa [wedge_pair_apply, dotProduct_single_one] using he
    let c := η p / ξ p
    have hη : η = c • ξ := by
      ext j
      change η j = η p / ξ p * ξ j
      field_simp [hp]
      linarith [H j]
    refine ⟨c, ?_⟩
    rw [hη]
    ext v
    simp [covec_apply, smul_dotProduct]
end CartanClassicalInstantonSymbols
