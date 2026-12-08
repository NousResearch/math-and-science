import Lemmas.FourSyzygyReplay
namespace F4Sp3Sp1InstantonComplex.FourSyz
-- All 504 indices in this slab, with bounded kernel reductions and no globally unfolded forall.
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000
theorem part2c (j : Fin 12) : ∀ i : Fin 42, test (4032+42*j.val+i.val) := by fin_cases j <;> decide +kernel
end F4Sp3Sp1InstantonComplex.FourSyz
