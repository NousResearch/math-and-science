import Lemmas.PrimeTent
open Real Set MeasureTheory
namespace V7
noncomputable section
def winC (P p : ℕ) : ℝ := log ((p:ℝ)+1) - log (P:ℝ)
def winRad (P : ℕ) : ℝ := 1/(20*(P:ℝ))
def winI (P p : ℕ) : Set ℝ := Icc (winC P p - winRad P) (winC P p + winRad P)
theorem winI_disjoint {P p q : ℕ} (hP : 0 < P) (hpq : p < q) (hq : q ≤ 2*P) : Disjoint (winI P p) (winI P q) := by
  have hP' : (0:ℝ)<P := by exact_mod_cast hP
  have hP1 : (1:ℝ)≤P := by exact_mod_cast hP
  have hh : (p:ℝ)+1 ≤ q := by exact_mod_cast hpq
  have hq' : (q:ℝ)≤2*P := by exact_mod_cast hq
  have h1 : (0:ℝ)<(p:ℝ)+1 := by positivity
  have h2 : (0:ℝ)<(q:ℝ)+1 := by positivity
  have H := Real.one_sub_inv_le_log_of_pos (div_pos h2 h1)
  rw [Real.log_div h2.ne' h1.ne', inv_div] at H
  have hgap : 2*winRad P < 1-((p:ℝ)+1)/((q:ℝ)+1) := by
    unfold winRad
    field_simp
    nlinarith [mul_nonneg hP'.le (sub_nonneg.mpr hh)]
  apply Set.disjoint_left.mpr
  intro x hx hy
  have u := hx.2
  have v := hy.1
  change x ≤ winC P p + winRad P at u
  change winC P q - winRad P ≤ x at v
  unfold winC at *
  linarith
theorem windowIntervalEnergy {P : ℕ} (hP : 0<P) (S : Finset ℕ) (hS : ∀ p ∈ S, p ≤ 2*P) (f : ℝ → ℂ) (a : ℝ) (ha : 0 ≤ a) (hf : Integrable (fun x => ‖f x‖^2)) (h : ∀ p ∈ S, ∀ x ∈ winI P p, a ≤ ‖f x‖) : (S.card:ℝ)*(2*winRad P)*a^2 ≤ ∫ x, ‖f x‖^2 := by
  have hd : (S:Set ℕ).PairwiseDisjoint (winI P) := by
    intro p hp q hq hn
    rcases lt_or_gt_of_ne hn with hl | hl
    · exact winI_disjoint hP hl (hS q hq)
    · exact (winI_disjoint hP hl (hS p hp)).symm
  have hr : 0 ≤ winRad P := by unfold winRad; positivity
  have hj (p : ℕ) (hp : p∈S) : (2*winRad P)*a^2 ≤ ∫ x in winI P p, ‖f x‖^2 := by
    have H := setIntegral_mono_on (μ := volume) (f := fun _ : ℝ => a^2) (g := fun x => ‖f x‖^2) (s := winI P p) (integrableOn_const measure_Icc_lt_top.ne) hf.integrableOn measurableSet_Icc (fun x hx => pow_le_pow_left₀ ha (h p hp x hx) 2)
    have hv : volume.real (winI P p) = 2*winRad P := by unfold winI; rw [Real.volume_real_Icc_of_le (by linarith)]; ring
    rwa [setIntegral_const,hv,smul_eq_mul] at H
  calc
    _ = ∑ _p ∈ S, (2*winRad P)*a^2 := by simp; ring
    _ ≤ _ := Finset.sum_le_sum hj
    _ = _ := (integral_biUnion_finset S (s := winI P) (fun _ _ => measurableSet_Icc) hd (fun _ _ => hf.integrableOn)).symm
    _ ≤ _ := setIntegral_le_integral hf (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
end
end V7
