import Lemmas.CMResidues
import Lemmas.SignedMassOfResidues

theorem V7.signedMass (hs : V7.Spectral) : ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p → ∀ h ∈ V7.window p, ∃ S : Finset (ZMod p × ZMod p), (Real.sqrt p / (90 * Real.log p)-5)*((p:ℝ)-1)/2 ≤ (S.card : ℝ) ∧ ∀ z ∈ S, z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ V7.disc z.1 z.2 ≠ 0 ∧ V7.traceZ p z.1 z.2 = (p : ℤ)+1-h := by
  classical
  obtain ⟨p₀,h₀⟩ := V7.cmResidues hs
  refine ⟨max p₀ 17, ?_⟩
  intro p hp hlarge h hh
  have hp17 : 17 ≤ p := (Nat.le_max_right _ _).trans hlarge
  obtain ⟨J,hcard,hres⟩ := h₀ p ((Nat.le_max_left _ _).trans hlarge) h hh
  let t : ℤ := (p:ℤ)+1-h
  have ht : |(t:ℝ)| < Real.sqrt p := by
    simpa only [t, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one] using (Finset.mem_filter.mp hh).2.2.2.1
  obtain ⟨S,hS,hprop⟩ := V7.signedMassOfResidues p hp17 t ht J (by simpa only [t, Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_natCast] using hres)
  refine ⟨S, le_trans ?_ hS, hprop⟩
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_right (by linarith) (by exact_mod_cast (show (0:ℤ) ≤ p-1 by omega))
