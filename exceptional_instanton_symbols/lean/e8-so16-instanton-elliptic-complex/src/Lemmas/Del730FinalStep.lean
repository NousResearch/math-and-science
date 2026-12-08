import Lemmas.Del730Stage660
import Lemmas.Del730Last
namespace E8So16InstantonComplex.Del730
open Sparse E8So16InstantonComplex.Stream
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
set_option Elab.async false
lemma last_step : checkpoint b660 ((small.drop 660).take 70) = some b730 := by decide +kernel
end E8So16InstantonComplex.Del730
