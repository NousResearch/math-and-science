import Lemmas.PackedDelB01
namespace E7Spin12Sp1InstantonComplex.PackedFour
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192
packedDelBTable delB06a delB06a_spec := [([-2,0,0,0,0,2,2],126)]
packedDelBTable delB06b delB06b_spec := [([-2,-2,0,0,0,0,2],130)]
def delB06 := delB06a ++ delB06b
theorem delB06_spec : ∀ p ∈ delB06, qcRepRank true p.1 = p.2 := by
  intro p h; exact (List.mem_append.mp h).elim (delB06a_spec p) (delB06b_spec p)
end E7Spin12Sp1InstantonComplex.PackedFour
