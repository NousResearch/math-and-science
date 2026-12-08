import Lemmas.QuartWeightFinalInterface
import Lemmas.QuartFullNext100
import Lemmas.QuartFullNext195
import Lemmas.QuartFullNext327RankA
import Lemmas.QuartFullNext327B
import Lemmas.Quart668RankA
import Lemmas.Quart668RankB
import Lemmas.Quart1036Rank
import Lemmas.QuartZeroFullRank
namespace E8E7Sp1InstantonComplex
open QuartWeights QuartSym Replay.QuartNum
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem extraFull (x : Nat × Nat) (hx : x ∈ extrasF) : valid false x := by
  simp only [extrasF,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next100.fullRank
  · exact Next195.fullRank
  · exact Next327A.fullRank
  · exact Next327B.fullRank
  · exact Cert668A.fullRank
  · exact Cert668B.fullRank
  · exact Q1036.fullRank
  · exact ZeroFull.fullRank
private def fullChart := fullVals ++ extrasF
private def chartNormalized := eval% fullChart.map (ct false)
private lemma lastChart : (fullChart.map (ct false)).drop 44 = chartNormalized.drop 44 := by rw [←List.map_drop]; decide +kernel
check_canon_slices fullChart vs chartNormalized using false from 0 to 44 stride 4 via lastChart as fullChartCorrect
private theorem subsetFull : (representatives false).all (fun p => chartNormalized.contains p) = true := by decide +kernel
attribute [local irreducible] fullChart chartNormalized canonFast canonKey representatives fullVals extrasF
theorem four_full : idealDim false 4 false = 823788 := by
  apply full_of_representatives
  intro w n hw
  have hm : (w,n) ∈ chartNormalized := List.contains_iff_mem.mp (List.all_eq_true.mp subsetFull _ hw)
  rw [←show fullChart.map (ct false) = chartNormalized from fullChartCorrect] at hm
  obtain ⟨⟨a,b⟩,hab,e⟩ := List.mem_map.mp hm
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
  subst w; subst n
  rw [fast_eq,canon_rank]
  unfold fullChart at hab
  exact (List.mem_append.mp hab).elim (fullPart _) (extraFull _)
end E8E7Sp1InstantonComplex
