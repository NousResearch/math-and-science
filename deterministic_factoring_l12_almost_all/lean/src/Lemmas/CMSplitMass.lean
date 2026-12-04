import Lemmas.CMSplitCharacter
namespace V7
open Real
noncomputable def cmSplitSet (d : ℤ) (Y : ℝ) : Finset ℕ := (samplerPrimes Y).filter (fun r => jacobiSym d r ≠ -1)
theorem cmSplitMass (hs : Spectral) : ∃ K : ℝ, 0<K ∧ ∀ (d : ℤ), d≠0 → ∀ Y : ℝ, exp 4 ≤ Y → samplerErr K Y 1 ≤ 1/4 → samplerErr K Y (4*d.natAbs) ≤ 1/4 → 1/4 ≤ ∑ r ∈ cmSplitSet d Y, weight Y r := by
  classical
  obtain ⟨K,hK,H⟩ := hs
  refine ⟨K,hK,?_⟩; intro d hd Y hY h1 hM
  let M := 4*d.natAbs
  have ha := Int.natAbs_pos.mpr hd
  have hm : 1<M := by dsimp [M];omega
  have : NeZero M := ⟨by omega⟩
  let S := samplerPrimes Y
  obtain ⟨χ,hχ⟩ := cmJacobiExists d hd
  have atZero (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q) (hc : q=1 ∨ ψ≠1) : ‖(∑ r ∈ S,(weight Y r:ℂ)*ψ (r:ZMod q))-(if q=1 then 1 else 0)‖ ≤ samplerErr K Y q := by
    simpa [S,samplerPrimes,tent,samplerErr] using H q ψ hc Y 0 hY
  have unitOne (r : ℕ) : (1:DirichletCharacter ℂ 1) (r:ZMod 1)=1 := by rw [Subsingleton.elim (r:ZMod 1) 1,map_one]
  have mass := atZero 1 1 (Or.inl rfl)
  simp only [unitOne,mul_one,ite_true,← Complex.ofReal_sum] at mass
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at mass
  have hw (r : ℕ) : 0 ≤ weight Y r := mul_nonneg (div_nonneg (log_natCast_nonneg r) (by positivity)) (le_max_left _ _)
  have hsum : -(1/4:ℝ) ≤ ∑ r ∈ S,weight Y r*(jacobiSym d r:ℝ) := by
    by_cases hc : χ = 1
    · apply le_trans (by norm_num : -(1/4:ℝ) ≤ 0);apply Finset.sum_nonneg;intro r hr;apply mul_nonneg (hw r)
      have hr' := (Finset.mem_filter.mp hr).2.2
      have hh := hχ r hr';rw [hc] at hh
      by_cases hu : IsUnit (r:ZMod M)
      · rw [MulChar.one_apply hu] at hh;have hh' : (1:ℤ)=jacobiSym d r := by exact_mod_cast hh
        simp [←hh']
      · rw [MulChar.map_nonunit _ hu] at hh;have hh' : (0:ℤ)=jacobiSym d r := by exact_mod_cast hh
        simp [←hh']
    · have h := atZero M χ (Or.inr hc)
      rw [ite_eq_right (by omega : M≠1),sub_zero] at h
      have he : (∑ r ∈ S,(weight Y r:ℂ)*χ (r:ZMod M)) = ((∑ r ∈ S,weight Y r*(jacobiSym d r:ℝ)):ℝ) := by
        push_cast;apply Finset.sum_congr rfl;intro r hr;rw [hχ r (Finset.mem_filter.mp hr).2.2]
      rw [he,Complex.norm_real,Real.norm_eq_abs] at h
      linarith [(abs_le.mp h).1]
  have hb : ∑ r ∈ S,(weight Y r + weight Y r * (jacobiSym d r:ℝ)) ≤ 2*∑ r ∈ cmSplitSet d Y,weight Y r := by
    unfold cmSplitSet;rw [Finset.sum_filter,Finset.mul_sum];apply Finset.sum_le_sum;intro r hr
    rcases jacobiSym.trichotomy d r with hh|hh|hh <;> simp [hh] <;> linarith [hw r]
  rw [Finset.sum_add_distrib] at hb;linarith [(abs_le.mp mass).1]
end V7
