import Lemmas.Q4FullReplay
import Lemmas.Q4ReplayBridge
namespace E6Sp4InstantonComplex.Q4Replay
attribute [local irreducible] bucket fastRow fullRank q4Matrix q4Weights
/-- Eight groups of four even residues, plus the empty odd residues. -/
theorem full_from_groups (h : ∀ (k : Fin 8) (i : Fin 4), FullOK ⟨8*k.val+2*i.val,by omega⟩) : (∑ w ∈ q4Weights, (q4Matrix false w).rank) = 28638 := by
  apply Eq.trans (total_from_buckets false fullRank _) fullRank_sum
  intro b
  change FullOK b
  by_cases hb : b.val % 2 = 0
  · let k : Fin 8 := ⟨b.val / 8,by omega⟩
    let i : Fin 4 := ⟨b.val % 8 / 2,by omega⟩
    have he : (⟨8*k.val+2*i.val,by omega⟩ : Fin 64) = b := by apply Fin.ext; dsimp [k,i]; omega
    exact he ▸ h k i
  · exact fullOdd b hb
end E6Sp4InstantonComplex.Q4Replay
