import Lemmas.Del730Stage590
import Lemmas.Del730Stage450
namespace E8So16InstantonComplex.Del730
open Sparse E8So16InstantonComplex.Stream
open private a450 from Lemmas.Del730Stage590
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
set_option Elab.async false
private lemma ep : a450 = b450 := by decide +kernel
private lemma rd : rows (buildBasis b450) = b450 := by decide +kernel
lemma s590 : space (small.take 590) = space b590 := block b450 b590 small 450 140 (ep ▸ c590) rd s450
end E8So16InstantonComplex.Del730
