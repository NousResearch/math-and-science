import Lemmas.Q4DeletedReplay
import Lemmas.Q4ReplayBridge
namespace E6Sp4InstantonComplex.Q4Replay
attribute [local irreducible] bucket fastRow q4Weights q4Matrix deletedRanks
/-- Merge the eight local quartic elimination certificates. -/
theorem deleted_from_groups (h0 : ∀ i : Fin 4, deletedOK ⟨0+2*i.val,by omega⟩) (h1 : ∀ i : Fin 4, deletedOK ⟨8+2*i.val,by omega⟩) (h2 : ∀ i : Fin 4, deletedOK ⟨16+2*i.val,by omega⟩) (h3 : ∀ i : Fin 4, deletedOK ⟨24+2*i.val,by omega⟩) (h4 : ∀ i : Fin 4, deletedOK ⟨32+2*i.val,by omega⟩) (h5 : ∀ i : Fin 4, deletedOK ⟨40+2*i.val,by omega⟩) (h6 : ∀ i : Fin 4, deletedOK ⟨48+2*i.val,by omega⟩) (h7 : ∀ i : Fin 4, deletedOK ⟨56+2*i.val,by omega⟩) : (∑ w ∈ q4Weights, (q4Matrix true w).rank) = 27204 := by
  have hall (j : Fin 8) (i : Fin 4) : deletedOK ⟨8*j.val+2*i.val,by omega⟩ := by
    fin_cases j
    · exact h0 i
    · exact h1 i
    · exact h2 i
    · exact h3 i
    · exact h4 i
    · exact h5 i
    · exact h6 i
    · exact h7 i
  refine (total_from_buckets true deletedRanks ?_).trans deletedRanks_sum
  intro b
  change deletedOK b
  by_cases hb : b.val % 2 = 0
  · let i : Fin 4 := ⟨b.val % 8 / 2,by omega⟩
    let j : Fin 8 := ⟨b.val / 8,by omega⟩
    have he : b = (⟨8*j.val+2*i.val,by omega⟩ : Fin 64) := by ext; dsimp [i,j]; omega
    rw [he]; exact hall j i
  · exact deletedOdd b hb
end E6Sp4InstantonComplex.Q4Replay
