import Lemmas.WindowPhysicalFourier
open Finset MeasureTheory Real FourierTransform Complex Set
open scoped Real FourierTransform
namespace V7
noncomputable section
private lemma transF (F : ℝ→ℂ) (a t : ℝ) : 𝓕 (fun x:ℝ => F (x-a)) t = cexp (-I*(2*π*t)*a)*𝓕 F t := by
  have H := congrFun (VectorFourier.fourierIntegral_comp_add_right 𝐞 volume (innerₗ ℝ) F (-a)) t
  change 𝓕 (fun x => F (x + -a)) t = 𝐞 ((innerₗ ℝ) (-a) t) • 𝓕 F t at H
  simpa only [sub_eq_add_neg] using H.trans (show 𝐞 ((innerₗ ℝ) (-a) t) • 𝓕 F t = _ by
    rw [Circle.smul_def,smul_eq_mul,Real.fourierChar_apply]; congr 2; simp; ring)
private lemma sumF {ι : Type*} (S : Finset ι) (G : ι → ℝ → ℂ) (hG : ∀ i ∈ S, Integrable (G i)) (t : ℝ) : 𝓕 (fun x => ∑ i ∈ S, G i x) t = ∑ i ∈ S, 𝓕 (G i) t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Real.fourier_eq]
  | @insert i s hi ih =>
    have h1 := hG i (by simp)
    have h2 : ∀ j ∈ s, Integrable (G j) := fun j hj => hG j (by simp [hj])
    have eq : (fun x => ∑ j ∈ insert i s, G j x) = G i+(fun x => ∑ j ∈ s, G j x) := by funext x; simp [hi]
    rw [eq,Finset.sum_insert hi,←ih h2]
    exact congrFun (VectorFourier.fourierIntegral_add (e := 𝐞) (L := innerₗ ℝ) continuous_fourierChar (by fun_prop) h1 (integrable_finsetSum s h2)) t
def winTuples (Y : ℝ) (k : ℕ) := Fintype.piFinset (fun _ : Fin k => winPr Y)
def winAt (Y : ℝ) {k : ℕ} (v : Fin k → ℕ) : ℝ := ∑ i, Real.log (v i/Y)
def winWt (Y : ℝ) {k : ℕ} (v : Fin k → ℕ) : ℝ := ∏ i, weight Y (v i)
def winAtoms (Y δ : ℝ) (k : ℕ) (x : ℝ) : ℂ := ∑ v ∈ winTuples Y k, (winWt Y v:ℂ)*(winK δ (x-winAt Y v):ℂ)
lemma winHatPow (Y t : ℝ) (k : ℕ) : winHat Y t^k = ∑ v ∈ winTuples Y k, (winWt Y v:ℂ)*cexp (-I*t*(winAt Y v:ℂ)) := by
  let wc := fun r : ℕ => (weight Y r:ℂ)*cexp (-I*t*(Real.log (r/Y):ℂ))
  calc
    _ = ∏ _i : Fin k, ∑ r ∈ winPr Y, wc r := by simp [winHat,wc]
    _ = _ := Finset.prod_univ_sum (fun _ : Fin k => winPr Y) (fun _ r => wc r)
    _ = _ := by
      apply Finset.sum_congr rfl; intro v hv
      simp only [wc,Finset.prod_mul_distrib,winWt,winAt,ofReal_prod,ofReal_sum,Finset.mul_sum,Complex.exp_sum]
lemma winKInt {δ : ℝ} (hd : 0 < δ) : Integrable (fun x : ℝ => (winK δ x:ℂ)) := (((integrable_comp_div_iff triangle hd.ne').mpr (winTriCont.integrable_of_hasCompactSupport winTriCompact)).div_const δ).ofReal
lemma winAtomsInt {δ : ℝ} (hd : 0 < δ) (Y : ℝ) (k : ℕ) : Integrable (winAtoms Y δ k) := integrable_finsetSum _ (fun v _ => ((winKInt hd).comp_sub_right (winAt Y v)).const_mul (winWt Y v:ℂ))
theorem windowAtomsFourier {δ : ℝ} (hd : 0 < δ) (Y : ℝ) (k : ℕ) (t : ℝ) : 𝓕 (winAtoms Y δ k) t = winHat Y (2*π*t)^k *tent ((2*π*δ)*t) := by
  rw [winHatPow,Finset.sum_mul]
  unfold winAtoms
  rw [sumF _ _ (fun v _ => ((winKInt hd).comp_sub_right (winAt Y v)).const_mul (winWt Y v:ℂ))]
  apply Finset.sum_congr rfl; intro v hv
  let F := fun x : ℝ => (winK δ x:ℂ)
  have H := congrFun (VectorFourier.fourierIntegral_const_smul 𝐞 volume (innerₗ ℝ) (fun x:ℝ => F (x-winAt Y v)) (winWt Y v:ℂ)) t
  change 𝓕 (fun x : ℝ => (winWt Y v:ℂ) * F (x-winAt Y v)) t = (winWt Y v:ℂ)*𝓕 (fun x : ℝ => F (x-winAt Y v)) t at H
  rw [H, transF]
  change (winWt Y v:ℂ)*(_*𝓕 (fun x:ℝ => (winK δ x:ℂ)) t) = _
  rw [winKFourier hd]; push_cast; ring_nf
end
end V7
