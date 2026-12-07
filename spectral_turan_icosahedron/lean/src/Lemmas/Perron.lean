import Lemmas.FiniteRayleigh
open SpectralTuranIcosahedron Matrix
open scoped Classical

theorem icoPerron {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) : ∃ x : Fin n → ℝ, (∀ v, 0 ≤ x v) ∧ (∑ v, x v) = n ∧ ∀ v, (∑ w, if G.Adj v w then x w else 0) = icoRad G * x v := by
  classical
  obtain ⟨⟨y, hy, hqy⟩, hbound⟩ := icoFiniteRayleigh hn G
  let z : Fin n → ℝ := fun i => |y i|
  have hz (i) : 0 ≤ z i := abs_nonneg _
  have hnorm : normSq z = 1 := by simpa [z, normSq] using hy
  have hmono : quadForm G y ≤ quadForm G z := by
    unfold quadForm
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    by_cases h : G.Adj i j
    · simpa [h, z, abs_mul] using le_abs_self (y i * y j)
    · simp [h]
  have hq : quadForm G z = icoRad G := by
    have H := hbound z
    rw [hnorm, mul_one] at H
    exact le_antisymm H (hqy ▸ hmono)
  let A := G.adjMatrix ℝ
  let M := icoRad G • (1 : Matrix (Fin n) (Fin n) ℝ) - A
  have hA (x : Fin n → ℝ) (i : Fin n) : (A *ᵥ x) i = ∑ j, if G.Adj i j then x j else 0 := by
    simp [A, Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, ite_mul]
  have hAx (x : Fin n → ℝ) : x ⬝ᵥ A *ᵥ x = quadForm G x := by
    simp only [dotProduct, hA, quadForm, Finset.mul_sum, mul_ite, mul_zero]
  have hMx (x : Fin n → ℝ) : M *ᵥ x = icoRad G • x - A *ᵥ x := by
    simp [M, Matrix.sub_mulVec, Matrix.smul_mulVec]
  have hform (x : Fin n → ℝ) : star x ⬝ᵥ M *ᵥ x = icoRad G * normSq x - quadForm G x := by
    rw [star_trivial, hMx, dotProduct_sub, dotProduct_smul, hAx]
    simp [dotProduct, normSq, pow_two]
  have hM : M.PosSemidef := by
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨(Matrix.isHermitian_one.smul (by exact star_trivial _)).sub (G.isHermitian_adjMatrix ℝ), ?_⟩
    intro x
    rw [hform]
    exact sub_nonneg.mpr (hbound x)
  have hk : M *ᵥ z = 0 := hM.dotProduct_mulVec_zero_iff.mp (by rw [hform, hnorm, hq]; ring)
  rw [hMx, sub_eq_zero] at hk
  have hs : 0 < ∑ i, z i := by
    by_contra! h
    have hz0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hz i)).mp (le_antisymm h (Finset.sum_nonneg fun i _ => hz i))
    have he (i) : z i = 0 := hz0 i (Finset.mem_univ _)
    simp [normSq, he] at hnorm
  let c := (n : ℝ) / ∑ i, z i
  refine ⟨fun i => c * z i, fun i => mul_nonneg (div_nonneg (Nat.cast_nonneg _) hs.le) (hz i), ?_, ?_⟩
  · rw [← Finset.mul_sum]; exact div_mul_cancel₀ _ hs.ne'
  · intro v
    calc
      (∑ w, if G.Adj v w then c * z w else 0) = c * (A *ᵥ z) v := by simp [hA, Finset.mul_sum, mul_ite]
      _ = icoRad G * (c * z v) := by rw [← hk]; change c * (icoRad G * z v) = _; ring
