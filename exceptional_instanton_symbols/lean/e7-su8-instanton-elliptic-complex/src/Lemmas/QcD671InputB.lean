import Lemmas.QcD671InputA
namespace E7Su8InstantonComplex.QcPacked.D671
open LowRankCert LowRankCert.Packed
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
set_option Elab.async false
open R693 (sh5 sh6 sh7 sh8)
d671_cert_batch 5 sh5 b5 t5
d671_cert_batch 6 sh6 b6 t6
d671_cert_batch 7 sh7 b7 t7
d671_cert_batch 8 sh8 b8 t8
noncomputable def batches := Del671.b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8
theorem tags : rs.map tag = batches.map Prod.fst := by
  refine (mapTagged R693.short).trans ?_
  unfold batches
  simp only [R693.short, List.map_append, t0, t1, t2, t3, t4, t5, t6, t7, t8]
end E7Su8InstantonComplex.QcPacked.D671
