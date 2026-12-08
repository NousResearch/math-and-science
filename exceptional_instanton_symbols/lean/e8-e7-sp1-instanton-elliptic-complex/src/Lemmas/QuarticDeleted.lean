import Lemmas.QuartWeightFinalInterface
import Lemmas.QuartDelTable340
import Lemmas.QuartDelLoss668A
import Lemmas.QuartDelLoss668B
import Lemmas.QuartDelLoss972
import Lemmas.QuartDelLoss938
import Lemmas.QuartZeroDeletedRank
import Lemmas.QuartZeroFullRank
namespace E8E7Sp1InstantonComplex
open QuartWeights QuartSym Replay.QuartNum Replay.QuartNum.LowDel
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false
private def missingD : List (Nat × Nat) := [(11420733682060,938),(13482317984144,620),(13482317988236,614),(13548820838862,620),(13548825033038,614),(13548959250762,586),(13619756937488,614),(13619756937612,1785),(13619756941580,586),(15818780193164,972)]
private lemma validD (x : Nat × Nat) (hx : x ∈ missingD) : valid true x := by
  simp only [missingD,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact high938
  · exact base668b.1
  · exact base668b.2.1
  · exact base668a.1
  · exact base668a.2.1
  · exact base668a.2.2
  · exact base668b.2.2.1
  · exact ZeroDeleted.rank_of_full ZeroFull.fullRank
  · exact base668b.2.2.2
  · exact high972
private def rawDel := ranks340 ++ missingD
private def snapshotD := eval% rawDel
private lemma snap_eq : rawDel = snapshotD := by decide +kernel
private lemma srcD (p : Nat × Nat) (hp : p ∈ snapshotD) : valid true p := by
  rw [←snap_eq] at hp; exact (List.mem_append.mp hp).elim (proof340 p) (validD p)
private def normalizedD := eval% snapshotD.map (ct true)
private lemma canonEnd : (snapshotD.map (ct true)).drop 559 = normalizedD.drop 559 := by rw [←List.map_drop]; decide +kernel
check_canon_slices snapshotD vs normalizedD using true from 0 to 559 stride 5 via canonEnd as canonicalDelFinal
private theorem subsetD : (representatives true).all (fun p => p.2 == 0 || normalizedD.contains p) = true := by decide +kernel
private def zerosD := (representatives true).filter (fun p => p.2 == 0)
private theorem zRanks : zerosD.all (MP.test true) = true := by decide +kernel
attribute [local irreducible] snapshotD normalizedD representatives canonFast canonKey
theorem four_deleted : idealDim false 4 true = 808804 := by
  apply deleted_of_representatives
  intro w n hw
  have hc := List.all_eq_true.mp subsetD _ hw
  rcases Bool.or_eq_true_iff.mp hc with hz|hh
  · apply MP.of_all zRanks
    exact List.mem_filter.mpr ⟨hw,hz⟩
  · have hm := List.contains_iff_mem.mp hh
    rw [←show snapshotD.map (ct true) = normalizedD from canonicalDelFinal] at hm
    obtain ⟨⟨a,b⟩,hab,e⟩ := List.mem_map.mp hm
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
    subst w; subst n
    rw [fast_eq,canon_rank]
    exact srcD _ hab
end E8E7Sp1InstantonComplex
