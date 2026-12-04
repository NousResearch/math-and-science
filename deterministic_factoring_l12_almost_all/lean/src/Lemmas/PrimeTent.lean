import Lemmas.TentRightIntegr
import Lemmas.TentHorizontal
import Lemmas.TentVertical
namespace V7
noncomputable section
def ZeroFree := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), 1/2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0
def scale (x : ℕ) (c : ℝ) := Real.exp (c*(Real.log (x:ℝ))^(1/2:ℝ)*(Real.log (Real.log (x:ℝ)))^(1-(1/2:ℝ)))
def weight (Y : ℝ) (r : ℕ) : ℝ := Real.log r / r * max 0 (1 - |Real.log (r/Y)|)
def tent (t : ℝ) : ℂ := if t=0 then 1 else ((Real.sin (t/2)/(t/2))^2 : ℝ)
def Spectral : Prop := ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q = 1 ∨ χ ≠ 1) → ∀ (Y t : ℝ), Real.exp 4 ≤ Y → ‖(∑ r ∈ (Finset.range (Nat.ceil (Real.exp 1*Y)+1)).filter (fun r => r.Prime ∧ Odd r), (weight Y r : ℂ)*χ (r : ZMod q)*Complex.exp (-Complex.I*t*(Real.log (r/Y) : ℂ))) - (if q=1 then tent t else 0)‖ ≤ K*(Real.sqrt Y)⁻¹*(Real.log Y)^2*Real.log (q*(3+|t|))
theorem nonprincipalLogDeriv (h : ZeroFree) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (v σ a M : ℝ) (ha : 0 < a) (hσ : 1/2+a ≤ σ) (h2 : σ ≤ 2) (hM : 0 < M) (hg : ∀ w ∈ Metric.ball ((2 : ℂ)+v*Complex.I) (3/2 : ℝ), ‖χ.LFunction w‖ ≤ ‖χ.LFunction ((2:ℂ)+v*Complex.I)‖*Real.exp M) : ‖deriv χ.LFunction ((σ : ℂ)+v*Complex.I)/χ.LFunction ((σ : ℂ)+v*Complex.I)‖ ≤ 24*M/a^2 := by
  let c : ℂ := 2+v*Complex.I
  have hr (w : ℂ) (hw : w ∈ Metric.ball c (3/2 : ℝ)) : 1/2 < w.re := by
    have H := Complex.abs_re_le_norm (w-c)
    rw [← Complex.dist_eq] at H
    have HH := Metric.mem_ball.mp hw
    simp [c,Complex.sub_re] at H
    linarith [neg_abs_le (w.re-2)]
  have hd : DifferentiableOn ℂ χ.LFunction (Metric.ball c (3/2 : ℝ)) := fun w _ => (χ.differentiableAt_LFunction w (Or.inr hχ)).differentiableWithinAt
  have H := zeroFreeDiskLogDeriv (F := χ.LFunction) (c := c) (z := (σ:ℂ)+v*Complex.I) (R := 3/2) (M := M) (δ := a/2) (by norm_num) hM (by positivity) hd (fun w hw => h q χ w (hr w hw) (Or.inl hχ)) hg (by
    rw [Complex.dist_eq]; have eq : (σ:ℂ)+v*Complex.I-c = ((σ-2:ℝ):ℂ) := by dsimp [c]; push_cast; ring
    rw [eq, Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith : σ-2 ≤ 0)]; linarith)
  exact H.trans_eq (by ring)
open Complex MeasureTheory Set
private theorem tentPhi (t:ℝ) : tentK (-(t:ℂ)*I) = tent t := by
  rcases eq_or_ne t 0 with rfl|ht
  · simp [tentK,tent]
  have ht' : (t:ℂ)≠0 := by exact_mod_cast ht
  rw [tent,ite_eq_right ht,tentK,ite_eq_right (mul_ne_zero (neg_ne_zero.mpr ht') I_ne_zero)]
  have h : cexp (-(t:ℂ)*I)+cexp (-(-(t:ℂ)*I))=2*Complex.cos t := by rw [Complex.cos]; simp [neg_mul];ring
  rw [h,←ofReal_cos,show Real.cos t=1-2*(Real.sin (t/2))^2 by convert Real.cos_two_mul_eq_one_sub (t/2) using 2;ring];push_cast; field_simp [ht',I_ne_zero];ring_nf;simp [I_sq]

theorem tentShift (h:ZeroFree) (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q) (hχ:q=1 ∨ χ≠1) (Y t:ℝ) (hY:Real.exp 4≤Y) : (((2*Real.pi)⁻¹:ℝ):ℂ)*(∫ v, tentRight χ Y t v) = (if q=1 then tent t else 0)+(((2*Real.pi)⁻¹:ℝ):ℂ)*(∫ v, tentLeft χ Y t v) := by
  have hy : 0<Y := (Real.exp_pos _).trans_le hY
  have hy1 : 1≤Y := (Real.one_le_exp (by norm_num : (0:ℝ)≤4)).trans hY
  have hl : 4≤Real.log Y := by simpa using Real.log_le_log (Real.exp_pos _) hY
  let a := (Real.log Y)⁻¹
  have ha : 0<a := by dsimp [a];positivity
  have hb : a≤1/4 := by dsimp [a];rw [inv_eq_one_div,div_le_div_iff₀ (by linarith) (by norm_num)];linarith
  obtain ⟨g,hd,he⟩ := tentPoleRemoval χ (h q χ) hχ (Y:=Y) (t:=t) hy
  have ll (v:ℝ) : tentF χ Y t (stripPt (1/2+a) v) = tentLeft χ Y t v := by simp [tentF,tentW,tentLeft,stripPt,shiftedS,mul_assoc,a]
  have rr (v:ℝ) : tentF χ Y t (stripPt 2 v) = tentRight χ Y t v := by
    have e : stripPt 2 v=rightS v+1 := by dsimp [stripPt,rightS];ring
    rw [e];simp [tentF,tentW,tentRight,mul_assoc]
  have hi := (Classical.choose_spec tentVertical).2 q χ (h q χ) hχ Y t hY
  have H := stripResidueShift (show 1/2+a<1 by linarith) (show (1:ℝ)<2 by norm_num) (tentF χ Y t) g (if q=1 then tentW Y t 1 else 0) (fun z hz => hd z (by linarith [hz.1])) (fun z hz => he z (by linarith [hz.1])) (by simpa only [ll] using hi.1) (by simpa only [rr] using tentRightIntegr χ (t:=t) hy) (tentHorizontal χ (h q χ) hχ hy1 ha (by linarith) he)
  have hw : tentW Y t 1=tent t := by simpa [tentW,neg_mul] using tentPhi t
  simp only [rr,ll,hw] at H
  rw [H,mul_add,←mul_assoc];push_cast;rw [inv_mul_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)),one_mul]

theorem primeTent : ZeroFree → Spectral := by
  intro h; obtain ⟨K,hK,vertical⟩ := tentVertical
  refine ⟨24+K,by linarith,?_⟩
  intro q _ χ hχ Y t hY
  have hl : 4 ≤ Real.log Y := by simpa using Real.log_le_log (Real.exp_pos _) hY
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hlog : 1 ≤ Real.log (q*(3+|t|)) := by rw [← Real.log_exp 1]; apply Real.log_le_log (Real.exp_pos _); have h0 := le_mul_of_one_le_left (show 0≤3+|t| by positivity) hq; linarith [Real.exp_one_lt_three,abs_nonneg t]
  have he := (tentRightLine χ Y t ((Real.exp_pos _).trans_le hY)).trans (tentShift h q χ hχ Y t hY)
  have hv := (vertical q χ (h q χ) hχ Y t hY).2
  have hn : ‖(((2*Real.pi)⁻¹:ℝ):ℂ)‖ ≤ 1 := by rw [Complex.norm_of_nonneg (by positivity), inv_le_one₀ (by positivity)]; linarith [Real.pi_gt_three]
  let main : ℂ := if q=1 then tent t else 0
  change ‖oddPrimeTent χ Y t-main‖ ≤ _
  calc _ = ‖(oddPrimeTent χ Y t-mangoldtTent χ Y t)+(mangoldtTent χ Y t-main)‖ := by congr 1; abel
       _ ≤ _ := norm_add_le _ _
       _ ≤ 24*(Real.sqrt Y)⁻¹*Real.log Y + K*(Real.sqrt Y)⁻¹*(Real.log Y)^2*Real.log (q*(3+|t|)) := by
         apply add_le_add (tentPowerRemoval χ Y t hY); rw [he]; change ‖main+_ -main‖ ≤ _; rw [add_sub_cancel_left, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hn).trans hv
       _ ≤ _ := by
         have h1 : Real.log Y ≤ (Real.log Y)^2*Real.log (q*(3+|t|)) := by nlinarith [mul_le_mul_of_nonneg_left hlog (sq_nonneg (Real.log Y)), sq_nonneg (Real.log Y-1)]
         nlinarith [mul_le_mul_of_nonneg_left h1 (show 0≤24*(Real.sqrt Y)⁻¹ by positivity)]
end
end V7
