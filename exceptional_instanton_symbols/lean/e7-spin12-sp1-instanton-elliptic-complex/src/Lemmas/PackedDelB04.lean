import Lemmas.PackedDelB01
namespace E7Spin12Sp1InstantonComplex.PackedFour
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192
packedDelBTable delB04a delB04a_spec := [([0,0,0,0,0,4,0],70)]
packedDelBTable delB04b delB04b_spec := [([-2,0,0,2,2,2,0],86)]
packedDelBTable delB04c delB04c_spec := [([-2,-2,0,0,2,2,0],90)]
packedDelBTable delB04d delB04d_spec := [([-2,-2,-2,-2,0,0,0],91)]
def delB04 := delB04a ++ delB04b ++ delB04c ++ delB04d
theorem delB04_spec : ∀ p ∈ delB04, qcRepRank true p.1 = p.2 := by
  intro p h; simp only [delB04,List.mem_append] at h
  rcases h with ((h|h)|h)|h
  · exact delB04a_spec _ h
  · exact delB04b_spec _ h
  · exact delB04c_spec _ h
  · exact delB04d_spec _ h
end E7Spin12Sp1InstantonComplex.PackedFour
