import Lemmas.RealDimensionsProved
import Lemmas.RealSplit
import Lemmas.AxisSymmetry
import Lemmas.ExposedRank
import Lemmas.Hamming
import Lemmas.AxisCokernel
import Lemmas.RanksTwo
import Lemmas.ProjectedComplex
import Lemmas.WedgeSquare
import Lemmas.SymbolLinear
import Lemmas.Gap
namespace E8So16InstantonComplex
private theorem ideal_one (d : Bool) : idealDim 1 d = 0 := by
  apply Submodule.finrank_eq_zero.mpr
  change (⊥ : Submodule ℂ (CF 1)).map _ = ⊥
  exact Submodule.map_bot _
private theorem axis_lb (k : ℕ) (x : CV) (m : Fin 128) (hx : x m ≠ 0) : (Nat.choose 128 (k+1) - idealDim (k+1) false) - (Nat.choose 127 (k+1) - idealDim (k+1) true) ≤ splitRank k x := by rw [← axis_cokernel, ← axis_symmetry k m]; exact exposed_rank hamming_homogeneous k x m hx
theorem real_exact_through_two (x : V) (hx : x ≠ 0) : (d0 x).ker = ⊥ ∧ (d1 x).ker = (d0 x).range ∧ (d2 x).ker = (d1 x).range := by
  obtain ⟨_,_,f,hf,hr⟩ := real_split fermion_congruence
  obtain ⟨m,hm⟩ : ∃ m, f x m ≠ 0 := by by_contra! h; exact hf x hx (funext h)
  obtain ⟨r0,r1,r2,_⟩ := hr x
  have h2 := ranks_two; have h3 := ranks_three
  simp only [← weight_blocks] at h2 h3
  have a0 := axis_lb 0 _ m hm; have a1 := axis_lb 1 _ m hm; have a2 := axis_lb 2 _ m hm
  norm_num [ideal_one,h2.1,h2.2,h3.1,h3.2,Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial] at a0 a1 a2
  rw [← r0] at a0; rw [← r1] at a1; rw [← r2] at a2
  obtain ⟨i0,i1,_⟩ := projected_complex wedge_square x
  have t0 : Module.finrank ℝ (Form 0) = 1 := by simpa only [Nat.choose_zero_right] using form_dimension 0
  have t1 : Module.finrank ℝ (Form 1) = 128 := by simpa only [Nat.choose_one_right] using form_dimension 1
  have q2 := real_quadratic_dims.2
  have n0 := LinearMap.finrank_range_add_finrank_ker (d0 x)
  have n1 := LinearMap.finrank_range_add_finrank_ker (d1 x)
  have n2 := LinearMap.finrank_range_add_finrank_ker (d2 x)
  exact ⟨Submodule.finrank_eq_zero.mp (by omega),(Submodule.eq_of_le_of_finrank_le i0 (by omega)).symm,(Submodule.eq_of_le_of_finrank_le i1 (by omega)).symm⟩
theorem real_gap_unconditional : GapStatement := by
  obtain ⟨A,B,_,hA,hB,_⟩ := symbol_linear
  obtain ⟨c,hc,hgap⟩ := uniform_gap_of_symbol_exactness A B (fun x hx => by rw [hB,hA,(real_exact_through_two x hx).2.2])
  refine ⟨c,hc,?_⟩; intro x y hy
  rw [L2,LinearMap.comp_apply,LinearMap.adjoint_inner_left,real_inner_self_eq_norm_sq]
  rw [← hA] at hy; simpa only [hB] using hgap x y hy
end E8So16InstantonComplex
