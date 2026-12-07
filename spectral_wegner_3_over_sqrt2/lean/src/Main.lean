import Lemmas.SWComponents
import Lemmas.SWTree
import Lemmas.SWShape
import Lemmas.SWPacking
import Lemmas.SWShort
import Lemmas.SWLong
open scoped Classical
namespace SpectralWegner3Sqrt2
theorem spectral_wegner_3_over_sqrt2 :
    ∀ (k : ℕ), 1 ≤ k →
    ∀ (r : ℝ), 1 ≤ r → r ≤ 3 / Real.sqrt 2 →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), SpectralRadiusLe G r →
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (C : Finset (Fin m)),
      SpectralRadiusLe H r ∧ IsCliqueIn (graphPower H k) C ∧ HasProperColoring (graphPower G k) C.card := by
  intro k hk r _ hu n G hs
  refine swComponents k r ?_ n G hs
  intro a A hc hA
  by_cases ht : A.IsAcyclic
  · exact swTree A ⟨hc, ht⟩ r hA
  obtain ⟨hr,L,h,⟨M⟩⟩ := swCyclicShape A r hc ht hu hA
  have hp := swPacking M r hu hA
  by_cases hshort : L/2 ≤ k
  · exact swShort M r hA hk hp hshort
  exact swLong M hk r hr hu hA hp (by omega)
end SpectralWegner3Sqrt2
