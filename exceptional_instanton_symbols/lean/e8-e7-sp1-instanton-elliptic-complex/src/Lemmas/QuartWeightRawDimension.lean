import Lemmas.QuartWeightPair0
import Lemmas.QuartWeightPair32
import Lemmas.QuartWeightPair64
import Lemmas.QuartWeightAllComb
import Lemmas.QuartWeightGeometry
namespace E8E7Sp1InstantonComplex.QuartWeights
open Replay QuartSym
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
attribute [local irreducible] inputRow inputPair cells cellKeys
private theorem allBands : inputBand 0 112 = true := band_append 0 64 48 (band_append 0 32 32 (band_append 0 16 16 band0 band16) (band_append 32 16 16 band32 band48)) (band_append 64 32 16 (band_append 64 16 16 band64 band80) band96)
theorem weight_pairs (a b : Nat) (hab : a<b) (hb : b<112) : chartOK pairReps (wt a+wt b) := by
  have ha : a ∈ List.range' 0 112 := List.mem_range'_1.mpr ⟨by omega,by omega⟩
  have t : inputRow a = true := List.all_eq_true.mp allBands a ha
  unfold inputRow at t
  have u := List.all_eq_true.mp t b (List.mem_range.mpr hb)
  apply input_ok _ _ (.inr rfl); simpa only [inputPair,hab,ite_true] using u
def weighted (w : List (Nat × Nat)) (f : Nat → Nat) := (w.map (fun p => p.2 * f p.1)).sum
theorem raw_dimension (d : Bool) : idealDim false 4 d = weighted (rawTable d) (blockRank d) := by
  obtain ⟨hn,hs⟩ := cells_geometry d
  have h := sum_of_cover d (cells d) _ hn (fun r hr => (hs r hr).1) (fun r hr => (hs r hr).2) (fun g a b hab hb _ => by rw [show gw g + wt a + wt b = (wt a+wt b)+gw g by omega]; exact sum_covered d _ _ (weight_pairs a b hab hb) (weight_generators g) weight_combinations)
  simpa only [weighted,rawTable,List.map_map,Function.comp_def] using h
end E8E7Sp1InstantonComplex.QuartWeights
