import Lemmas.WindowFourierInversion
open Finset Real FourierTransform Set
namespace V7
noncomputable section
lemma winAtomCenter {P k : ℕ} {Y : ℝ} (hY : 0 < Y) (hP : 0<P) (hyk : Y^k=(P:ℝ)/2) (v : Fin k → ℕ) (hv : v∈winTuples Y k) : winAt Y v = winAtomAt P (∏ i,v i) := by
  have hf (i : Fin k) : (v i).Prime := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hv i)).2.1
  have hn : ∀ i:Fin k, (v i:ℝ) ≠ 0 := fun i => by exact_mod_cast (hf i).ne_zero
  have hM : (∏ i, (v i:ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)
  unfold winAt winAtomAt
  simp_rw [Real.log_div (hn _) hY.ne']
  rw [Finset.sum_sub_distrib,←Real.log_prod (fun i _ => hn i)]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Real.log_pow,hyk,Nat.cast_prod]
  rw [log_div (by positivity) (by norm_num),log_div (mul_ne_zero (by norm_num) hM) (by positivity),log_mul (by norm_num) hM]; ring
lemma winAtomsOnInterval {P p k : ℕ} (hP : 0 < P) (hp : 4 ≤ p) {Y d x : ℝ} (hY : 0<Y) (hyk : Y^k=(P:ℝ)/2) (hd : 0 < d) (hwidth : d+winRad P ≤ 1/(8*sqrt p)) (hx : x∈winI P p) (h2 : 2 ≤ scale p 2) (hscale : exp 1*Y+1 ≤ scale p 2) : (winAtoms Y d k x).re ≤ (((winOrders p).card:ℝ)+1)*k.factorial*((log (exp 1*Y+1))^k/((p:ℝ)/4)*(1/d)) := by
  let B := log (exp 1*Y+1)
  have cap (v : Fin k → ℕ) (hv : v∈winTuples Y k) (i : Fin k) : (v i).Prime ∧ Odd (v i) ∧ (v i:ℝ) ≤ scale p 2 ∧ log (v i) ≤ B := by
    have H := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hv i)
    have he : (v i : ℝ) ≤ ⌈exp 1*Y⌉₊ := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp H.1)
    have hh := he.trans (Nat.ceil_lt_add_one (by positivity : 0≤exp 1*Y)).le
    exact ⟨H.2.1,H.2.2,hh.trans hscale, log_le_log (by exact_mod_cast H.2.1.pos) hh⟩
  have hh := windowBadAtomBound (Y:=Y) hP hp hd (log_nonneg (by linarith [mul_pos (exp_pos 1) hY] : 1≤exp 1*Y+1)) hwidth hx h2 _ cap
  unfold winAtoms
  simp only [Complex.re_sum,←Complex.ofReal_mul,Complex.ofReal_re,winWt]
  convert hh using 1
  apply Finset.sum_congr rfl; intro v hv; rw [winAtomCenter hY hP hyk v hv]
lemma winCenterRange {P p : ℕ} (hP : 100 ≤ P) (h1 : P ≤ p) (h2 : p ≤ 2*P) {x δ : ℝ} (hx : x∈winI P p) (hd : δ ≤ 1/100) : |x|+δ ≤ 4/5 := by
  have hp : (100:ℝ) ≤ P := by exact_mod_cast hP
  have h0 : (0:ℝ)<P := by linarith
  have h1' : (P:ℝ)≤p := by exact_mod_cast h1
  have h2' : (p:ℝ)≤2*P := by exact_mod_cast h2
  have hp' : (0:ℝ)<p+1 := by positivity
  have hc : 0≤winC P p := by unfold winC; linarith [Real.log_le_log h0 (by linarith : (P:ℝ)≤p+1)]
  have hc' : winC P p ≤ 7/10+1/100 := by
    have H := Real.log_le_sub_one_of_pos (div_pos hp' (mul_pos (by norm_num : (0:ℝ)<2) h0))
    rw [Real.log_div hp'.ne' (by positivity),Real.log_mul (by norm_num) h0.ne'] at H
    have e : ((p:ℝ)+1)/(2*P) ≤ 1+1/100 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    unfold winC; linarith [Real.log_two_lt_d9]
  have hr : winRad P ≤ 1/100 := by unfold winRad; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have H1 := hx.1; have H2 := hx.2
  change winC P p-winRad P ≤ x at H1; change x ≤ winC P p+winRad P at H2
  have hh : |x|≤3/4 := abs_le.mpr ⟨by linarith,by linarith⟩
  linarith
def winDelta (P : ℕ) : ℝ := 1/(100*sqrt P)
lemma winWidth {P p : ℕ} (hP : 0 < P) (h1 : P ≤ p) (h2 : p ≤ 2*P) : winDelta P + winRad P ≤ 1/(8*sqrt p) := by
  have hP' : (1:ℝ) ≤ P := by exact_mod_cast hP
  have hp : (0:ℝ)<p := by exact_mod_cast hP.trans_le h1
  have hP0 : (0:ℝ)<P := by positivity
  have H1 := sq_sqrt hP0.le
  have H2 := sq_sqrt hp.le
  have H3 : (p:ℝ) ≤ 2*P := by exact_mod_cast h2
  have hs : sqrt p ≤ 2*sqrt P := by nlinarith [sqrt_nonneg (p:ℝ),sqrt_nonneg (P:ℝ),sq_nonneg (sqrt p-2*sqrt P)]
  have hsP : sqrt P ≤ P := sqrt_le_iff.mpr ⟨hP0.le,by nlinarith [mul_nonneg hP0.le (sub_nonneg.mpr hP')]⟩
  have h4 : 1/(20*(P:ℝ)) ≤ 1/(20*sqrt P) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have hspos := sqrt_pos.mpr hP0
  have hppos := sqrt_pos.mpr hp
  calc
    _ ≤ 1/(100*sqrt P)+1/(20*sqrt P) := by unfold winRad winDelta; linarith
    _ ≤ 1/(16*sqrt P) := by field_simp; linarith
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by linarith)
def winScalarPacket (K : ℝ) (P n : ℕ) (Y R T a : ℝ) : Prop := let k := n+1; let δ := winDelta P; let d := 2*π*δ; let E := K*(sqrt Y)⁻¹*(log Y)^2*log (3+2*π*T); let C := (1+E)^k+1; let out := 2*R*(k*E*(1+E)^k)+2*(C*4/d^2)/T; let mid := 2*(4/(2*π*R)^2+E)^k; exp 4 ≤ Y ∧ Y^k=(P:ℝ)/2 ∧ 0 < R ∧ R ≤ T ∧ 0 < a ∧ (∀ p : ℕ, P ≤ p → p ≤ 2*P → 2 ≤ scale p 2 ∧ exp 1*Y+1 ≤ scale p 2 ∧ (sqrt p/scale p 2+1)*k.factorial*((log (exp 1*Y+1))^k/((p:ℝ)/4)*(1/δ)) + (a+out) ≤ (1/8:ℝ)^k/2) ∧ mid^2*(5*π/d) ≤ (P:ℝ)^(2/3:ℝ)*(2*winRad P)*a^2
theorem windowQuantitative (hs : Spectral) : ∃ K : ℝ, 0<K ∧ ∀ {P n : ℕ} {Y R T a : ℝ}, 100 ≤ P → winScalarPacket K P n Y R T a → ∀ S : Finset ℕ, (∀ p ∈ S, P ≤ p ∧ p ≤ 2*P ∧ ((winOrders p).card:ℝ)<sqrt p/scale p 2) → (S.card:ℝ) ≤ (P:ℝ)^(2/3:ℝ) := by
  obtain ⟨K,hK,H⟩ := windowFourierCount hs
  refine ⟨K,hK,?_⟩
  intro P n Y R T a hP packet S hS
  obtain ⟨hY,hy,hR,hT,ha,hpts,hfin⟩ := packet
  have hP0 : 0 < P := by omega
  have hd : 0 < winDelta P := by unfold winDelta; positivity
  have hd' : winDelta P ≤ 1/100 := by unfold winDelta; apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); nlinarith [one_le_sqrt.mpr (show (1:ℝ) ≤ P by exact_mod_cast hP0)]
  have hY0 : 0 < Y := (exp_pos _).trans_le hY
  have hB0 : 0 ≤ log (exp 1*Y+1) := log_nonneg (by linarith [mul_pos (exp_pos 1) hY0])
  have bound := H P S Y (2*π*winDelta P) R T a (n+1) hP0 (fun p hp => (hS p hp).2.1) hY (by positivity) hR hT ha.le (by
    intro p hp x hx
    obtain ⟨h1,h2,hbad⟩ := hS p hp
    obtain ⟨hsm,hYsm,hsmall⟩ := hpts p h1 h2
    have H1 := winAtomsOnInterval hP0 (by omega : 4 ≤ p) hY0 hy hd (winWidth hP0 h1 h2) hx hsm hYsm
    have hh : (winAtoms Y (winDelta P) (n+1) x).re ≤ (sqrt p/scale p 2+1)*(n+1).factorial*((log (exp 1*Y+1))^(n+1)/((p:ℝ)/4)*(1/winDelta P)) := H1.trans (by gcongr)
    have HL := winReferenceLower hd n x (winCenterRange hP h1 h2 hx hd')
    rw [windowFourierInversion hd]
    have he := Complex.abs_re_le_norm (winAtoms Y (winDelta P) (n+1) x-(winReference (winDelta P) n x:ℂ))
    simp only [Complex.sub_re,Complex.ofReal_re] at he
    apply le_trans _ ((neg_le_abs _).trans he)
    linarith only [hsmall,hh,HL])
  have B := bound.trans hfin
  exact le_of_mul_le_mul_right (le_of_mul_le_mul_right B (sq_pos_of_pos ha)) (by unfold winRad; positivity)
end
end V7
