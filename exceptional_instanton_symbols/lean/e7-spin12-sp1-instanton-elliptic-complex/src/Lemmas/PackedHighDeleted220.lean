import Lemmas.PackedHighRank
namespace E7Spin12Sp1InstantonComplex.PackedFour
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
private def ik : List QcRaw := eval% qcSources (repWt true [0,0,0,0,2,2,0])
private def mat : List RankCert.Row := eval% ik.map (fast true)
private theorem hs : qcSources (repWt true [0,0,0,0,2,2,0]) = ik := by decide +kernel
private theorem hm' : ik.map (fast true) = mat := by decide +kernel
private theorem hr : hRank 800 mat = some 220 := by decide +kernel
theorem high_deleted_220 : Module.finrank ℂ (qBlock true (repWt true [0,0,0,0,2,2,0])) = 220 := high_block_rank _ _ (by unfold batch; rw [hs,hm']) hr
end E7Spin12Sp1InstantonComplex.PackedFour
