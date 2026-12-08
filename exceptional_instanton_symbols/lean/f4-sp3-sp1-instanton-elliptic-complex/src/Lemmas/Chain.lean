import Lemmas.Frozen
namespace F4Sp3Sp1InstantonComplex
private def del {k : ℕ} (t : IncTuple (k+1)) (i : Fin (k+1)) : IncTuple k :=
  ⟨t.1 ∘ i.succAbove, t.2.comp (Fin.strictMono_succAbove i)⟩
private theorem del_swap {k : ℕ} (t : IncTuple (k+2)) (i : Fin (k+2)) (j : Fin (k+1)) :
    del (del t (i.succAbove j)) (j.predAbove i) = del (del t i) j := by
  apply Subtype.ext; funext l
  change t.1 ((i.succAbove j).succAbove ((j.predAbove i).succAbove l)) = t.1 (i.succAbove (j.succAbove l))
  rw [Fin.succAbove_succAbove_succAbove_predAbove]
private theorem del_sign {n : ℕ} (i : Fin (n+1)) (j : Fin n) :
    (-1 : ℝ)^i.val * (-1)^j.val + (-1)^(i.succAbove j).val * (-1)^(j.predAbove i).val = 0 := by
  by_cases h : j.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h]
    simp only [Fin.val_castSucc, Fin.val_pred]
    have hp : i.val ≠ 0 := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp
    rw [hm]; simp [pow_succ]; ring
  · have h' := le_of_not_gt h
    rw [Fin.succAbove_of_le_castSucc _ _ h', Fin.predAbove_of_le_castSucc _ _ h']
    simp [pow_succ]; ring
private theorem wedge_apply' {k} (x : V) (w : Form k) (t : IncTuple (k+1)) :
    (wedge1 x w) t = ∑ i, (-1 : ℝ)^i.val * x (t.val i) * w (del t i) := rfl
/-- Swapping the two deleted positions preserves the resulting tuple and reverses the sign. -/
theorem wedge1_square_zero {k : ℕ} (x : V) (a : Form k) : wedge1 x (wedge1 x a) = 0 := by
  classical
  ext t
  change (wedge1 x (wedge1 x a)) t = 0
  simp only [wedge_apply', Finset.mul_sum]
  let f : Fin (k+2) × Fin (k+1) → ℝ := fun ⟨i,j⟩ => (-1 : ℝ)^i.val * x (t.1 i) * ((-1 : ℝ)^j.val * x (t.1 (i.succAbove j)) * a (del (del t i) j))
  change (∑ i, ∑ j, f (i,j)) = 0
  rw [← Fintype.sum_prod_type]
  apply Finset.sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1))
  case hg₁ =>
    rintro ⟨i,j⟩ _
    dsimp only [f]
    rw [Fin.succAbove_succAbove_predAbove, del_swap]
    linear_combination x (t.1 i) * x (t.1 (i.succAbove j)) * a (del (del t i) j) * del_sign i j
  case hg₃ =>
    rintro ⟨i,j⟩ _ _ e
    exact Fin.succAbove_ne i j (congrArg Prod.fst e)
  case hg₄ =>
    rintro ⟨i,j⟩ _
    simp only [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]
  case g_mem => simp

theorem chain_zero (x : V) : LinearMap.range (d0 x) ≤ LinearMap.ker (d1 x) ∧ LinearMap.range (d1 x) ≤ LinearMap.ker (d2 x) ∧ LinearMap.range (d2 x) ≤ LinearMap.ker (d3 x) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    change Q2.orthogonalProjectionOnto (wedge1 x (wedge1 x a)) = 0
    rw [wedge1_square_zero, map_zero]
  · rintro _ ⟨a, rfl⟩
    change Q3.orthogonalProjectionOnto (wedge1 x (↑(sp3sp1Subspaceᗮ.orthogonalProjectionOnto (wedge1 x a)) : Form 2)) = 0
    apply Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero
    rw [Submodule.orthogonalProjectionOnto_orthogonal]
    change wedge1 x (wedge1 x a - sp3sp1Subspace.starProjection (wedge1 x a)) ∈ W3
    rw [map_sub, wedge1_square_zero, zero_sub]
    apply W3.neg_mem
    apply Submodule.subset_span
    exact ⟨x, _, (sp3sp1Subspace.orthogonalProjectionOnto _).property, rfl⟩
  · rintro _ ⟨a, rfl⟩
    change Q4.orthogonalProjectionOnto (wedge1 x (↑(W3ᗮ.orthogonalProjectionOnto (wedge1 x (a : Form 2))) : Form 3)) = 0
    apply Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero
    rw [Submodule.orthogonalProjectionOnto_orthogonal]
    change wedge1 x (wedge1 x (a : Form 2) - W3.starProjection (wedge1 x (a : Form 2))) ∈ W4
    rw [map_sub, wedge1_square_zero, zero_sub]
    apply W4.neg_mem
    apply Submodule.subset_span
    exact ⟨x, _, (W3.orthogonalProjectionOnto _).property, rfl⟩
end F4Sp3Sp1InstantonComplex
