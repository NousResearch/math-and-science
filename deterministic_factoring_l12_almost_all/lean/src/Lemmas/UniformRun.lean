import Lemmas.RunForSimulation
import Lemmas.AbsorbRuntime
namespace AlmostAllDetFactorL12
theorem uniformRun (D : ℕ) : ∃ (M : MultiTapeTM) (c C₀ : ℝ), 0 < c ∧ 0 < C₀ ∧ ∀ C ≥ C₀, ∀ N : ℕ, 4 ≤ N → M.outputsIn N (V7.search D N) (Nat.floor (C*V7.scale N c)) := by
  obtain ⟨P,K,b,hs⟩ := V7.stackSource D
  obtain ⟨M,k,hm⟩ := staticCompile P
  obtain ⟨c,C₀,hc,hC₀,ha⟩ := V7.absorbRuntime D (k*(K+3)) (b+1)
  refine ⟨M,c,C₀,hc,hC₀,?_⟩
  intro C hC N hN
  obtain ⟨s,hsteps,hout⟩ := hs N hN
  apply hm N s (V7.search D N) hout
  apply lt_of_le_of_lt _ (ha C hC N hN)
  have hd : (V7.search D N).size ≤ N.size := by
    rcases V7.searchSafe D N with h|h
    · simp [h]
    · exact Nat.size_le_size h.2.1.le
  let T := (N.size+1)^b * (V7.cutoff D N)^3
  have hT : 1 ≤ T := by change 0 < (N.size+1)^b * (2^_)^3; positivity
  have Hs : s ≤ K*T := by simpa [T,Nat.mul_assoc] using hsteps
  have H1 : T ≤ T*(N.size+1) := Nat.le_mul_of_pos_right _ (by omega)
  have H2 : (N.size+1) ≤ T*(N.size+1) := Nat.le_mul_of_pos_left _ hT
  have Hk := Nat.mul_le_mul_left K H1
  have Hbound : s+N.size+(V7.search D N).size+1 ≤ (K+3)*(T*(N.size+1)) := by rw [Nat.add_mul]; omega
  calc
    _ ≤ k*((K+3)*(T*(N.size+1))) := Nat.mul_le_mul_left k Hbound
    _ = _ := by dsimp [T]; rw [pow_succ]; ring
end AlmostAllDetFactorL12
