import Lemmas.PrimeTent
open Real Set MeasureTheory
namespace V7
noncomputable section
def winPr (Y : ℝ) := (Finset.range (Nat.ceil (exp 1*Y)+1)).filter (fun r => r.Prime ∧ Odd r)
def winHat (Y t : ℝ) : ℂ := ∑ r ∈ winPr Y, (weight Y r : ℂ)*Complex.exp (-Complex.I*t*(Real.log (r/Y) : ℂ))
theorem winSpectral (hs : Spectral) : ∃ K : ℝ, 0<K ∧ ∀ Y t : ℝ, exp 4 ≤ Y → ‖winHat Y t - tent t‖ ≤ K*(sqrt Y)⁻¹*(log Y)^2*log (3+|t|) := by
  obtain ⟨K,hK,h⟩ := hs
  refine ⟨K,hK,?_⟩
  intro Y t hY
  have H := h 1 1 (Or.inl rfl) Y t hY
  have hc (r : ℕ) : (1:DirichletCharacter ℂ 1) (r:ZMod 1) = 1 := MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr (by simp))
  simpa [winHat,winPr,hc] using H
lemma winTentOne (t : ℝ) : ‖tent t‖ ≤ 1 := by
  by_cases ht : t=0
  · simp [ht,tent]
  rw [tent,ite_eq_right ht,Complex.norm_real,Real.norm_eq_abs,abs_pow,abs_div]
  exact pow_le_one₀ (by positivity) ((div_le_one₀ (abs_pos.mpr (div_ne_zero ht (by norm_num)))).mpr Real.abs_sin_le_abs)
lemma winTentTail {t : ℝ} (ht : t≠0) : ‖tent t‖ ≤ 4/t^2 := by
  simp only [tent,ite_eq_right ht,Complex.norm_real,Real.norm_eq_abs,abs_pow,abs_div,div_pow,sq_abs]
  have A := pow_le_one₀ (abs_nonneg (sin (t/2))) (Real.abs_sin_le_one (t/2)) (n:=2)
  rw [sq_abs] at A
  calc
    _ ≤ 1 / (t^2/2^2) := div_le_div_of_nonneg_right A (by positivity)
    _ = 4/t^2 := by field_simp; ring
lemma winPowerLip (k : ℕ) {z w : ℂ} {E : ℝ} (hE : 0 ≤ E) (hw : ‖w‖ ≤ 1) (he : ‖z-w‖ ≤ E) : ‖z^k-w^k‖ ≤ (k:ℝ)*E*(1+E)^k := by
  have hz : ‖z‖ ≤ 1+E := by linarith [norm_sub_norm_le z w]
  induction k with
  | zero => simp
  | succ k ih =>
    have heq : z^(k+1)-w^(k+1) = (z^k-w^k)*z+w^k*(z-w) := by ring
    rw [heq]
    calc
      _ ≤ ‖(z^k-w^k)*z‖+‖w^k*(z-w)‖ := norm_add_le _ _
      _ ≤ ((k:ℝ)*E*(1+E)^k)*(1+E) + 1*E := by simpa only [norm_mul,norm_pow] using add_le_add (mul_le_mul ih hz (norm_nonneg _) (by positivity)) (mul_le_mul (by simpa using pow_le_one₀ (norm_nonneg w) hw (n:=k)) he (norm_nonneg _) (by norm_num))
      _ ≤ _ := by rw [pow_succ]; push_cast; nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith : 1 ≤ 1+E) (n:=k)) hE, mul_nonneg (by positivity : 0 ≤ E^2) (by positivity : 0 ≤ (1+E)^k)]
lemma winHatNorm (Y t : ℝ) : ‖winHat Y t‖ ≤ ‖winHat Y 0‖ := by
  have hw (r : ℕ) : 0 ≤ weight Y r := by
    unfold weight
    apply mul_nonneg _ (le_max_left _ _)
    by_cases hr : r=0
    · simp [hr]
    · exact div_nonneg (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr)) (by positivity)
  have e (r : ℕ) : ‖Complex.exp (-Complex.I*t*(log (r/Y):ℂ))‖ = 1 := by simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  have H := norm_sum_le (winPr Y) (fun r => (weight Y r:ℂ)*Complex.exp (-Complex.I*t*(log (r/Y):ℂ)))
  simp only [norm_mul,e,mul_one] at H
  simpa [winHat,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw _), ← Complex.ofReal_sum,abs_of_nonneg (Finset.sum_nonneg fun r _ => hw r)] using H
-- The three bounds are on exactly the Fourier transform of the weighted prime k-fold convolution difference.
theorem windowSpectralZones (hs : Spectral) : ∃ K : ℝ, 0<K ∧ ∀ (Y T R : ℝ) (k : ℕ), exp 4 ≤ Y → 0 ≤ T → 0 < R → let E := K*(sqrt Y)⁻¹*(log Y)^2*log (3+T); (∀ t, |t|≤T → ‖winHat Y t^k-tent t^k‖ ≤ k*E*(1+E)^k) ∧ (∀ t, R≤|t| → |t|≤T → ‖winHat Y t^k-tent t^k‖ ≤ 2*(4/R^2+E)^k) ∧ (∀ t, ‖winHat Y t^k-tent t^k‖ ≤ (1+E)^k+1) := by
  obtain ⟨K,hK,h⟩ := winSpectral hs
  refine ⟨K,hK,?_⟩
  intro Y T R k hY hT hR
  dsimp only
  let E := K*(sqrt Y)⁻¹*(log Y)^2*log (3+T)
  have hE : 0 ≤ E := by dsimp [E]; positivity [log_nonneg (by linarith : 1 ≤ 3+T)]
  have h1 (t : ℝ) (ht : |t| ≤ T) : ‖winHat Y t-tent t‖ ≤ E := (h Y t hY).trans (mul_le_mul_of_nonneg_left (log_le_log (by linarith [abs_nonneg t]) (by linarith)) (by positivity))
  refine ⟨fun t ht => winPowerLip k hE (winTentOne t) (h1 t ht),?_,?_⟩
  · intro t hrt ht
    have bt := (winTentTail (show t≠0 by rintro rfl; simp at hrt; linarith)).trans (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hR) (by nlinarith [sq_abs t,mul_self_le_mul_self hR.le hrt]))
    have bz : ‖winHat Y t‖ ≤ 4/R^2+E := by linarith [norm_sub_norm_le (winHat Y t) (tent t),h1 t ht]
    have bw : ‖tent t‖ ≤ 4/R^2+E := by linarith
    calc
      _ ≤ _ := norm_sub_le _ _
      _ ≤ 2*(4/R^2+E)^k := by simp only [norm_pow]; linarith [pow_le_pow_left₀ (norm_nonneg _) bz k,pow_le_pow_left₀ (norm_nonneg _) bw k]
  · intro t
    have h0 := h1 0 (by simpa)
    have bz : ‖winHat Y t‖ ≤ 1+E := by linarith [winHatNorm Y t,norm_sub_norm_le (winHat Y 0) (tent 0),winTentOne 0]
    calc
      _ ≤ _ := norm_sub_le _ _
      _ ≤ (1+E)^k+1 := by simp only [norm_pow]; exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) bz k) (pow_le_one₀ (norm_nonneg _) (winTentOne t))
end
end V7
