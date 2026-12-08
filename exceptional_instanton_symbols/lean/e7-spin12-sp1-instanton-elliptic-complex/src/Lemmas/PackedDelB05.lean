import Lemmas.PackedDelB01
namespace E7Spin12Sp1InstantonComplex.PackedFour
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192
packedDelBTable delB05a delB05a_spec := [([-2,-2,-2,0,0,2,0],91)]
packedDelBTable delB05b delB05b_spec := [([0,0,0,0,2,2,2],109)]
def delB05 := delB05a ++ delB05b
theorem delB05_spec : ∀ p ∈ delB05, qcRepRank true p.1 = p.2 := by
  intro p h; exact (List.mem_append.mp h).elim (delB05a_spec p) (delB05b_spec p)
end E7Spin12Sp1InstantonComplex.PackedFour
