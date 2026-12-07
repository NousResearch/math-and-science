import Lemmas.ExtremalFamily
import Lemmas.BestExists
import Lemmas.FiniteRayleigh
namespace SpectralTuranIcosahedron
theorem icosahedron_spectral_turan :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ G : SimpleGraph (Fin n), ¬ ContainsIcosahedron G →
      ∀ x : Fin n → ℝ, ∃ y : Fin n → ℝ,
        0 < normSq y ∧ quadForm G x * normSq y ≤ quadForm (extremalIcosa n) y * normSq x := by
  classical
  choose F hF using icoBestExists
  obtain ⟨N,hN⟩ := icoExtremalFamily F hF
  refine ⟨max N 1, ?_⟩
  intro n hn G hG x
  have hn' : 0 < n := by omega
  obtain ⟨⟨y,hy,hy'⟩,_⟩ := icoFiniteRayleigh hn' (extremalIcosa n)
  refine ⟨y, by rw [hy]; norm_num, ?_⟩
  rw [hy,hy',mul_one]
  exact ((icoFiniteRayleigh hn' G).2 x).trans (mul_le_mul_of_nonneg_right (((hF n).2 G hG).trans (hN n (by omega))) (icoNormSqNonneg x))
end SpectralTuranIcosahedron
