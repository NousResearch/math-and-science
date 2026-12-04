import Lemmas.TriangularMellin
open MeasureTheory Real Set
namespace V7
noncomputable section
def winRef : ℕ → ℝ → ℝ
 | 0 => triangle
 | k+1 => convolution triangle (winRef k) (ContinuousLinearMap.mul ℝ ℝ) volume
lemma winTriCont : Continuous triangle := by unfold triangle; fun_prop
lemma winTriCompact : HasCompactSupport triangle := by
  apply HasCompactSupport.intro (K := Icc (-1:ℝ) 1) isCompact_Icc
  intro x hx
  have h : 1 ≤ |x| := by by_contra! h; exact hx ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2.le⟩
  exact max_eq_left (by linarith)
lemma winRefRegular (k : ℕ) : Continuous (winRef k) ∧ HasCompactSupport (winRef k) ∧ (∀ t, 0≤winRef k t) := by
  induction k with
  | zero => exact ⟨winTriCont,winTriCompact,fun t => le_max_left _ _⟩
  | succ k ih =>
    refine ⟨ih.2.1.continuous_convolution_right _ winTriCont.locallyIntegrable ih.1,HasCompactSupport.convolution _ winTriCompact ih.2.1,?_⟩
    intro t; exact integral_nonneg (fun x => mul_nonneg (le_max_left _ _) (ih.2.2 _))
-- Exponential in k, hence exp(o(sqrt(log X log log X))); no variance estimate or odd parity is needed.
theorem windowRefLower (k : ℕ) (u : ℝ) (hu : |u|≤4/5) : (1/8:ℝ)^(k+1) ≤ winRef k u := by
  induction k generalizing u with
  | zero => dsimp [winRef,triangle]; linarith [le_max_right 0 (1-|u|)]
  | succ k ih =>
    obtain ⟨hc,_,hn⟩ := winRefRegular k
    let f := fun t => triangle t * winRef k (u-t)
    have hf : Integrable f := ((winTriCont.mul (hc.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport winTriCompact.mul_right)
    have nonn : 0 ≤ᵐ[volume] f := Filter.Eventually.of_forall fun t => mul_nonneg (le_max_left _ _) (hn _)
    let a : ℝ := if 0 ≤ u then 0 else -1/4
    have H (t : ℝ) (ht : t∈Icc a (a+1/4)) : (1/2)*(1/8:ℝ)^(k+1) ≤ f t := by
      have H1 := ht.1; have H2 := ht.2
      have U := abs_le.mp hu
      have h : |u-t|≤4/5 ∧ |t|≤1/4 := by
        dsimp only [a] at H1 H2
        split_ifs at H1 H2 <;> constructor <;> apply abs_le.mpr <;> constructor <;> linarith
      apply mul_le_mul _ (ih _ h.1) (by positivity) (le_max_left _ _)
      exact le_trans (by linarith [h.2] : 1/2 ≤ 1-|t|) (le_max_right _ _)
    have H1 := setIntegral_mono_on (s := Icc a (a+1/4)) (integrableOn_const measure_Icc_lt_top.ne) hf.integrableOn measurableSet_Icc H
    rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith),smul_eq_mul] at H1
    have H2 := setIntegral_le_integral (s := Icc a (a+1/4)) hf nonn
    change _ ≤ ∫ t, f t
    rw [pow_succ _ (k+1)]; linarith
end
end V7
