import Lemmas.CubicOrbitSmall
import Lemmas.CubicTotalsCompressed
namespace E8So16InstantonComplex
theorem c3_six_suffice
    (hF : (blockMatrix 1 false (![1,1,1,1,1,1,1,1] : Weight 3)).rank = 35)
    (h0 : (blockMatrix 1 true (![1,1,1,1,1,1,1,1] : Weight 3)).rank = 27)
    (h2 : (blockMatrix 1 true (![2,2,1,1,1,1,1,1] : Weight 3)).rank = 34)
    (h4 : (blockMatrix 1 true (![2,2,2,2,1,1,1,1] : Weight 3)).rank = 35)
    (h6 : (blockMatrix 1 true (![2,2,2,2,2,2,1,1] : Weight 3)).rank = 35)
    (h8 : (blockMatrix 1 true (![2,2,2,2,2,2,2,2] : Weight 3)).rank = 35) : blockTotal 3 false = 15232 ∧ blockTotal 3 true = 15112 := by
  apply c3_totals_compressed hF c3_base7 c3_base1
  intro j; by_cases h : (c3Cases (j.castLE (by decide))).full = 35
  · have hh : ∀ j : Fin 13, (c3Cases (j.castLE (by decide))).full = 35 → j=1 ∨ j=4 ∨ j=7 ∨ j=10 ∨ j=12 := by decide +kernel
    rcases hh j h with rfl|rfl|rfl|rfl|rfl; exacts [h0,h2,h4,h6,h8]
  · exact c3_small_deleted j h
end E8So16InstantonComplex
