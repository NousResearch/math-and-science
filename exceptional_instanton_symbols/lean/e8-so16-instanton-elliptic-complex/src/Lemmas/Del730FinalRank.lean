import Lemmas.Del730Stage660
import Lemmas.Del730Span590
import Lemmas.Del730Last
namespace E8So16InstantonComplex.Del730
open Sparse E8So16InstantonComplex.Stream
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
set_option Elab.async false
lemma final_rank : Module.finrank ℂ (space b730) = 730 := (echelon_rank 0 b730 (by decide +kernel)).trans b730_count
lemma s660 : space (small.take 660) = space b660 := block b590 b660 small 590 70 c660 (by decide +kernel) s590
lemma rep660 : rows (buildBasis b660) = b660 := by decide +kernel
end E8So16InstantonComplex.Del730
