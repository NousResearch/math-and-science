import Lemmas.PackedHighRank
namespace E7Spin12Sp1InstantonComplex.PackedFour
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
private def ik : List QcRaw := eval% qcSources (repWt false [0,0,0,0,2,2,0])
def mat242 : List RankCert.Row := eval% ik.map (fast false)
private theorem hs : qcSources (repWt false [0,0,0,0,2,2,0]) = ik := by decide +kernel
private theorem hm' : ik.map (fast false) = mat242 := by decide +kernel
theorem high_input_242 : batch false (repWt false [0,0,0,0,2,2,0]) = mat242 := by unfold batch; rw [hs,hm']
end E7Spin12Sp1InstantonComplex.PackedFour
