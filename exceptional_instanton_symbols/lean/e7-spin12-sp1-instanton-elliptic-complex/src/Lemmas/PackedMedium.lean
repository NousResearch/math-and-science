import Lemmas.PackedRank
namespace E7Spin12Sp1InstantonComplex.PackedFour
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192
noncomputable abbrev rr (k : List ℤ) := Module.finrank ℂ (qBlock false (repWt false k))
theorem medium_full : rr [-2,2,2,2,2,2,0] = 30 ∧ rr [-2,2,2,2,2,2,2] = 15 ∧ rr [0,0,0,0,0,0,4] = 16 ∧ rr [0,0,0,0,0,4,2] = 40 ∧ rr [0,0,0,0,2,2,4] = 4 ∧ rr [0,0,0,2,2,4,0] = 27 ∧ rr [0,0,0,2,2,4,2] = 14 ∧ rr [0,0,2,2,2,2,0] = 91 ∧ rr [0,0,2,2,2,2,2] = 47 ∧ rr [0,0,2,2,2,2,4] = 1 ∧ rr [0,2,2,2,2,4,0] = 9 ∧ rr [0,2,2,2,2,4,2] = 4 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply block_rank (f:=200) <;> decide +kernel
end E7Spin12Sp1InstantonComplex.PackedFour
