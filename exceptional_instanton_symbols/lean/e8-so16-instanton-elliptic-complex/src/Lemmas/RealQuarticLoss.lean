import Lemmas.RealLowExact
namespace E8So16InstantonComplex
open private rank_restrict filter_kernel restrictRows from Lemmas.AxisCokernel
open private axis_lb from Lemmas.RealLowExact
private lemma dcap (k : ℕ) : idealDim k true ≤ Nat.choose 127 k := by
  let P := rowFilter (notDeleted (k:=k) true)
  have a := P.finrank_range_add_finrank_ker
  have b := (restrictRows k).finrank_range_add_finrank_ker
  change Module.finrank ℂ ((splitIdeal k).map P) ≤ _
  apply le_trans (Submodule.finrank_mono (LinearMap.map_le_range (f:=P) (p:=splitIdeal k)))
  have e : P.ker = (restrictRows k).ker := filter_kernel k
  rw [e] at a
  exact le_of_eq ((Nat.add_right_cancel (a.trans b.symm)).trans (rank_restrict k))
theorem real_bounds_of_quartic_loss (loss : blockTotal 4 false ≤ blockTotal 4 true + 15112) : RealDims ∧ RealBounds := by
  refine ⟨real_dimensions_proved,?_⟩
  intro x hx
  obtain ⟨_,_,f,hf,hr⟩ := real_split fermion_congruence
  obtain ⟨m,hm⟩ : ∃ m, f x m ≠ 0 := by by_contra! h; exact hf x hx (funext h)
  obtain ⟨r0,r1,r2,r3⟩ := hr x
  have hk := axis_lb 3 _ m hm
  have cap := dcap 4
  simp only [← weight_blocks] at loss
  norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial] at hk cap
  have low := real_exact_through_two x hx
  have n0 := LinearMap.finrank_range_add_finrank_ker (d0 x)
  have n1 := LinearMap.finrank_range_add_finrank_ker (d1 x)
  have n2 := LinearMap.finrank_range_add_finrank_ker (d2 x)
  rw [low.1,finrank_bot] at n0
  rw [low.2.1] at n1
  rw [low.2.2,real_quadratic_dims.2] at n2
  simp only [form_dimension,Nat.choose_zero_right,Nat.choose_one_right] at n0 n1
  exact ⟨by omega,by omega,by omega,by omega⟩
end E8So16InstantonComplex
