import Lemmas.Qc693ReplayB
import Lemmas.Qc693ReplayC
namespace E7Su8InstantonComplex.QcPacked.R693
open LowRankCert.Packed
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option Elab.async false
def batches := b0++b1++b2++b3++b4++b5++b6++b7++b8
theorem replay : (run ∅ batches).map (fun t => t.size) = some 693 := by decide +kernel
end E7Su8InstantonComplex.QcPacked.R693
