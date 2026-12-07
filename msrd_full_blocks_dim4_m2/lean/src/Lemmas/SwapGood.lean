import Lemmas.HolePairBudget

theorem srSwapGood {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K] (a b : Fˣ → K) (hg : SRgood F K a b) : SRgood F K (fun i => b i⁻¹) (fun i => a i⁻¹) := by
  let M (i:Fˣ) (z:K) := z^(Fintype.card F+1)=algebraMap F K (i:F)
  have nz (i:Fˣ) (z:K) (h:M i z) : z≠0 := by
    rintro rfl; have hn : algebraMap F K (i:F) ≠ 0 := by simp
    apply hn; simpa [M] using h.symm
  have invM (i:Fˣ) (z:K) (h:M i z) : M i⁻¹ z⁻¹ := by simp [M,inv_pow,h,Units.val_inv_eq_inv_val]
  constructor
  · intro i j ij z hz e
    apply hg.1 i⁻¹ j⁻¹ (inv_injective.ne ij) z⁻¹ (invM _ _ hz)
    have hz0 := nz _ _ hz
    field_simp [hz0]; linear_combination e
  · intro i j k ij jk ik m n v nv ⟨hi,hj,hk⟩
    have sv : n ≠ 0 ∨ m ≠ 0 ∨ v ≠ 0 := by tauto
    apply hg.2 i⁻¹ j⁻¹ k⁻¹ (inv_injective.ne ij) (inv_injective.ne jk) (inv_injective.ne ik) n m v sv
    have trans (s : Fˣ) (h : ∃ z, M s z ∧ v*(b s⁻¹*z+a s⁻¹)=m*z+n) : ∃ z, M s⁻¹ z ∧ v*(a s⁻¹*z+b s⁻¹)=n*z+m := by
      obtain ⟨z,hz,e⟩ := h; refine ⟨z⁻¹, invM _ _ hz,?_⟩
      have hz0 := nz _ _ hz
      field_simp [hz0]; linear_combination e
    exact ⟨trans _ hi,trans _ hj,trans _ hk⟩
