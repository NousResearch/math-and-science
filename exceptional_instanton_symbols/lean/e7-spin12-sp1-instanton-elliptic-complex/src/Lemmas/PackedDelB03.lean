import Lemmas.PackedDelB01
namespace E7Spin12Sp1InstantonComplex.PackedFour
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192
packedDelBTable delB03a delB03a_spec := [([-2,-2,-2,-2,2,2,0],35), ([0,0,0,0,0,4,2],35)]
packedDelBTable delB03b delB03b_spec := [([-2,0,0,2,2,2,2],42), ([-2,-2,0,0,2,2,2],46)]
packedDelBTable delB03c delB03c_spec := [([-2,-2,-2,-2,0,0,2],47), ([-2,-2,-2,0,0,2,2],47)]
packedDelBTable delB03d delB03d_spec := [([0,0,2,2,2,2,0],69)]
def delB03 := delB03a ++ delB03b ++ delB03c ++ delB03d
theorem delB03_spec : ∀ p ∈ delB03, qcRepRank true p.1 = p.2 := by
  intro p h; simp only [delB03,List.mem_append] at h
  rcases h with ((h|h)|h)|h
  · exact delB03a_spec _ h
  · exact delB03b_spec _ h
  · exact delB03c_spec _ h
  · exact delB03d_spec _ h
end E7Spin12Sp1InstantonComplex.PackedFour
