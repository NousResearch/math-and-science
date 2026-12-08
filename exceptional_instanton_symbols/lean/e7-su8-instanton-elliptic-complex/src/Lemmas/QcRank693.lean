import Lemmas.Qc693LinkA
import Lemmas.PackedDigitsRemap
import Lemmas.PackedDigitsPayload
namespace E7Su8InstantonComplex.QcPacked.R693
open LowRankCert LowRankCert.Packed
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option Elab.async false
qc_input_shard p3 b3 sh3 x3 y3 z3
qc_input_shard p4 b4 sh4 x4 y4 z4
qc_input_shard p5 b5 sh5 x5 y5 z5
qc_input_shard p6 b6 sh6 x6 y6 z6
qc_input_shard p7 b7 sh7 x7 y7 z7
qc_input_shard p8 b8 sh8 x8 y8 z8
def short := sh0++sh1++sh2++sh3++sh4++sh5++sh6++sh7++sh8
lemma wide : short.map up = mat := by simp only [short,mat,List.map_append,x0,x1,x2,x3,x4,x5,x6,x7,x8]
lemma tags : short.map tag = batches.map Prod.fst := by simp only [short,batches,List.map_append,y0,y1,y2,y3,y4,y5,y6,y7,y8]
lemma inv : short.all invOK = true := by simp only [short,List.all_append,z0,z1,z2,z3,z4,z5,z6,z7,z8,Bool.and_self]
lemma central : Module.finrank ℂ (qcBlock false w) = 693 := by
  have h := remap_finrank short (lutGet upTree) (lutGet downTree) (by intro r hr q hq; exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp inv r hr) q hq))
  change Module.finrank ℂ (space (short.map up)) = _ at h
  rw [wide] at h; exact block_eq.trans (h.trans (payload_rank short batches tags replay))
end E7Su8InstantonComplex.QcPacked.R693
namespace E7Su8InstantonComplex.QcPacked
theorem full693 : Module.finrank ℂ (qcBlock false ![2,2,2,2,2,2,2,2]) = 693 := R693.central
end E7Su8InstantonComplex.QcPacked
