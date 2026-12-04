import Lemmas.SignedMass
import Lemmas.MarkedScale
import Lemmas.MarkedMassBound
namespace V7
theorem markedFibers (hs : Spectral) : ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p → good p → ∀ v : ZMod p, ¬ IsSquare v → ∃ a ∈ ({1,v} : Finset (ZMod p)), (p : ℝ)/scale p 3 ≤ ((fiber p a).card : ℝ) := by
  obtain ⟨p₀,H⟩ := signedMass hs
  refine ⟨max p₀ (max 4 ⌈Real.exp 1000000⌉₊), ?_⟩
  intro p hp hlarge hg v hv
  have Hp := (le_max_right _ _).trans hlarge
  have hp4 : 4 ≤ p := (le_max_left _ _).trans Hp
  have hl := Nat.ceil_le.mp ((le_max_right _ _).trans Hp)
  have he := Real.log_le_log (Real.exp_pos _) hl
  rw [Real.log_exp] at he
  obtain ⟨a,ha,hm⟩ := markedMassBound (by omega : 3<p) _ (H p ((le_max_left _ _).trans hlarge)) v hv
  exact ⟨a,ha,(markedScale p he hg).trans hm⟩
end V7
