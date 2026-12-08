import Lemmas.Homogeneity
import Lemmas.ExposedRank
import Lemmas.ExposingWeight
import Lemmas.AxisCokernel
import Lemmas.TwoRanks
namespace E8E7Sp1InstantonComplex
private theorem ideal_one (d : Bool) : idealDim false 1 d = 0 := by
  apply Submodule.finrank_eq_zero.mpr
  change (⊥ : Submodule ℂ (CF 1)).map _ = ⊥
  exact Submodule.map_bot _
theorem real_bounds_of_data (bridge : SplitBridge) (sym : ∀ k m, splitRank k (axis m) = splitRank k (axis 0))
    (hc : idealDim true 3 false = 14896 ∧ idealDim false 3 false = 15120 ∧ idealDim false 3 true = 14984)
    (h4 : idealDim false 4 false = 823788) (h4d : idealDim false 4 true = 808804) : RealDims ∧ RealBounds := by
  obtain ⟨e7,e136,c7,c136,f,hf,hr⟩ := bridge
  obtain ⟨h7,h2,h2d⟩ := ranks_two
  obtain ⟨h73,h3,h3d⟩ := hc
  have hp := W3.finrank_add_finrank_orthogonal
  have hp2 := e7sp1Subspace.finrank_add_finrank_orthogonal
  change Module.finrank ℝ W3 + Module.finrank ℝ Q3 = _ at hp
  change Module.finrank ℝ e7sp1Subspace + Module.finrank ℝ Q2 = _ at hp2
  rw [form_dimension] at hp hp2
  norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial] at hp hp2
  refine ⟨⟨by omega,by omega,by omega,by omega,by omega,by omega⟩,?_⟩
  intro x hx
  obtain ⟨m,hm⟩ : ∃ m, f x m ≠ 0 := by by_contra! h; exact hf x hx (funext h)
  obtain ⟨r0,r1,r2,r3⟩ := hr x
  rw [r0,r1,r2,r3]
  have b (k : ℕ) : (Nat.choose 112 (k+1) - idealDim false (k+1) false) - (Nat.choose 111 (k+1) - idealDim false (k+1) true) ≤ splitRank k (f x) := by
    rw [←axis_cokernel, ←sym k m]; exact exposed_rank homogeneous distance_sep k _ m hm
  have a0 := b 0; have a1 := b 1; have a2 := b 2; have a3 := b 3
  norm_num [ideal_one,h2,h2d,h3,h3d,h4,h4d,Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial] at a0 a1 a2 a3
  exact ⟨a0,a1,a2,a3⟩
end E8E7Sp1InstantonComplex
