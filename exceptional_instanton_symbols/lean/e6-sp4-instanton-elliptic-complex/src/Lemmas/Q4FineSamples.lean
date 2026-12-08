import Lemmas.Q4FineBuckets
namespace E6Sp4InstantonComplex.Q4Fine
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option Elab.async false
def calcRank (d : Bool) (b : Fin 512) : Option ℕ := ThreeEC.rank? 1024 ((bucket b).map (Q4Replay.fastRow d))
theorem d18 : calcRank true 18 = some 11 := by decide +kernel
theorem d260 : calcRank true 260 = some 47 := by decide +kernel
attribute [local irreducible] bucket color Q4Replay.fastRow weight piece calcRank
theorem rank_of_calc (d : Bool) (b : Fin 512) (n) (hk : calcRank d b = some n) : Module.finrank ℂ (piece color d b) = n := by
  apply (piece_eval color d b (bucket b) (bucket_spec b)).trans
  apply ThreeEC.table_rank (f:=1024); simpa only [calcRank] using hk
theorem sample_ranks : Module.finrank ℂ (piece color true 18) = 11 ∧ Module.finrank ℂ (piece color true 260) = 47 := ⟨rank_of_calc _ _ _ d18,rank_of_calc _ _ _ d260⟩
end E6Sp4InstantonComplex.Q4Fine
