import Lemmas.ChebRadical
open Polynomial

private theorem sb_amp_yes_core (p N : ℕ) (u t : ℝ) (hu : 0 ≤ u) (hNu : 1 ≤ (N:ℝ)*u) (ht : 1+2*u^2 ≤ t) :
    4*2^p ≤ ((Chebyshev.T ℝ ((N*(p+1):ℕ):ℤ)).eval t)^2 := by
  let z := t+Real.sqrt (t^2-1)
  have ht1 : 1 ≤ t := by nlinarith [sq_nonneg u]
  have hrad : 0 ≤ t^2-1 := by nlinarith [sq_nonneg (t-1)]
  have hsqrt : 2*u ≤ Real.sqrt (t^2-1) := (Real.le_sqrt (by positivity) hrad).2 (by nlinarith [sq_nonneg (t-1)])
  have hz : (1+u)^2 ≤ z := by dsimp [z]; nlinarith only [ht,hsqrt,sq_nonneg u]
  have hz0 : 0 ≤ z := le_trans (sq_nonneg _) hz
  have hber : 2 ≤ (1+u)^N := by linarith [one_add_mul_le_pow (show -2 ≤ u by linarith) N]
  have h4 : 4 ≤ z^N := calc
    (4:ℝ) = 2^2 := by norm_num
    _ ≤ ((1+u)^N)^2 := pow_le_pow_left₀ (by norm_num) hber 2
    _ = ((1+u)^2)^N := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ z^N := pow_le_pow_left₀ (sq_nonneg _) hz N
  have hbig : 4 * (2:ℝ)^p ≤ z^(N*(p+1)) := calc
    4 * (2:ℝ)^p ≤ 4 * 4^p := by gcongr; norm_num
    _ = 4^(p+1) := by rw [pow_succ]; ring
    _ ≤ (z^N)^(p+1) := pow_le_pow_left₀ (by norm_num) h4 _
    _ = _ := (pow_mul _ _ _).symm
  have hi : 0 ≤ (z⁻¹)^(N*(p+1)) := by positivity
  have hT := sb_cheb_radical (N*(p+1)) ht1
  change (Chebyshev.T ℝ _).eval t = (z^(N*(p+1))+(z⁻¹)^(N*(p+1)))/2 at hT
  have hT' : 2*(2:ℝ)^p ≤ (Chebyshev.T ℝ ((N*(p+1):ℕ):ℤ)).eval t := by linarith only [hbig,hi,hT]
  have h1 : 1 ≤ (2:ℝ)^p := one_le_pow₀ (by norm_num)
  calc
    4*2^p ≤ (2*2^p:ℝ)^2 := by nlinarith [mul_nonneg (by positivity : 0 ≤ (2:ℝ)^p) (sub_nonneg.mpr h1)]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hT' 2

private theorem sb_amp_upper (k : ℕ) {t : ℝ} (hl : -1 ≤ t) (hh : t ≤ 3) :
    ((Chebyshev.T ℝ (k:ℤ)).eval t)^2 ≤ (36:ℝ)^k := by
  by_cases ht : t ≤ 1
  · have h := Chebyshev.eval_T_real_mem_Icc (k:ℤ) ⟨hl,ht⟩
    calc
      _ ≤ (1:ℝ)^2 := sq_le_sq' h.1 h.2
      _ ≤ _ := by simpa using (one_le_pow₀ (n := k) (by norm_num : (1:ℝ) ≤ 36))
  · have ht1 : 1 ≤ t := le_of_lt (lt_of_not_ge ht)
    let z := t+Real.sqrt (t^2-1)
    have hz1 : 1 ≤ z := by dsimp [z]; linarith [Real.sqrt_nonneg (t^2-1)]
    have hz6 : z ≤ 6 := by
      have hs : Real.sqrt (t^2-1) ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_le_sq' (show -3 ≤ t by linarith) hh]⟩
      dsimp [z]; linarith
    have hzi : z⁻¹ ≤ 6 := le_trans (inv_le_one_of_one_le₀ hz1) (by norm_num)
    have hz0 : 0 ≤ z := by linarith
    have h₁ := pow_le_pow_left₀ hz0 hz6 k
    have h₂ := pow_le_pow_left₀ (inv_nonneg.mpr hz0) hzi k
    have hT := sb_cheb_radical k ht1
    change (Chebyshev.T ℝ (k:ℤ)).eval t = (z^k+(z⁻¹)^k)/2 at hT
    have havg : (Chebyshev.T ℝ (k:ℤ)).eval t ≤ (6:ℝ)^k := by linarith
    have hpos : 0 ≤ (Chebyshev.T ℝ (k:ℤ)).eval t := le_trans zero_le_one (Chebyshev.one_le_eval_T_real _ ht1)
    calc
      _ ≤ ((6:ℝ)^k)^2 := pow_le_pow_left₀ hpos havg _
      _ = ((6:ℝ)^2)^k := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ = _ := by norm_num

theorem sb_amplifier (p : ℕ) {R : ℝ} (hR : 1 ≤ R) : ∃ (k : ℕ) (Q : Polynomial ℝ), let X := Real.sqrt R * ((p:ℝ)+1); X ≤ (k:ℝ) ∧ (k:ℝ) ≤ 2*X ∧ Q.natDegree ≤ 2*k ∧ (∀ y : ℝ, -(2*R)-1 ≤ y → y ≤ 2*R-1 → 0 ≤ Q.eval y ∧ Q.eval y ≤ (36:ℝ)^k/(4*2^p)) ∧ (∀ y : ℝ, -(2*R)-1 ≤ y → y ≤ -1 → Q.eval y ≤ 1/(4*(2:ℝ)^p)) ∧ (∀ y : ℝ, 1 ≤ y → y ≤ 2*R-1 → 1 ≤ Q.eval y) := by
  let s := Real.sqrt R
  let N := ⌈s⌉₊
  let k := N*(p+1)
  let D := 4*(2:ℝ)^p
  let A : Polynomial ℝ := C R⁻¹ * (Polynomial.X + C (R+1))
  let Q : Polynomial ℝ := C D⁻¹ * ((Chebyshev.T ℝ (k:ℤ)).comp A)^2
  let t (y : ℝ) := (y+(R+1))/R
  have hR0 : 0 < R := by linarith
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr hR
  have hs0 : 0 < s := by linarith
  have hss : s^2 = R := Real.sq_sqrt hR0.le
  have hN : s ≤ (N:ℝ) := Nat.le_ceil s
  have hN' : (N:ℝ) ≤ 2*s := by have h := Nat.ceil_lt_add_one hs0.le; change (N:ℝ) < s+1 at h; linarith
  have hD : 0 < D := by dsimp [D]; positivity
  have hdeg : A.natDegree = 1 := by rw [show A = _ from rfl, natDegree_C_mul (inv_ne_zero hR0.ne'), natDegree_X_add_C]
  have hev (y : ℝ) : Q.eval y = ((Chebyshev.T ℝ (k:ℤ)).eval (t y))^2/D := by
    simp only [Q,A,t,eval_mul,eval_C,eval_pow,eval_comp,eval_add,eval_X,div_eq_inv_mul]
  have hlo (y : ℝ) (hy : -(2*R)-1 ≤ y) : -1 ≤ t y := (le_div_iff₀ hR0).2 (by linarith)
  refine ⟨k,Q,?_,?_,?_,?_,?_,?_⟩
  · change s * ((p:ℝ)+1) ≤ ((N*(p+1):ℕ):ℝ)
    push_cast
    exact mul_le_mul_of_nonneg_right hN (by positivity)
  · change ((N*(p+1):ℕ):ℝ) ≤ 2*(s*((p:ℝ)+1))
    push_cast
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hN' (by positivity)
  · apply (natDegree_C_mul_le _ _).trans
    simp [natDegree_pow,natDegree_comp,Chebyshev.natDegree_T,hdeg]
  · intro y hyL hyU
    rw [hev]
    refine ⟨div_nonneg (sq_nonneg _) hD.le, div_le_div_of_nonneg_right (sb_amp_upper k (hlo y hyL) ?_) hD.le⟩
    exact (div_le_iff₀ hR0).2 (by linarith)
  · intro y hyL hyU
    rw [hev]
    have hhi : t y ≤ 1 := (div_le_iff₀ hR0).2 (by linarith)
    have h := Chebyshev.eval_T_real_mem_Icc (k:ℤ) ⟨hlo y hyL,hhi⟩
    exact div_le_div_of_nonneg_right (by simpa using sq_le_sq' h.1 h.2) hD.le
  · intro y hy _
    rw [hev, one_le_div hD]
    have hNu : 1 ≤ (N:ℝ)*s⁻¹ := by rw [← div_eq_mul_inv]; exact (one_le_div hs0).2 hN
    apply sb_amp_yes_core p N s⁻¹ (t y) (inv_nonneg.mpr hs0.le) hNu
    rw [inv_pow,hss]
    apply (le_div_iff₀ hR0).2
    calc
      (1+2*R⁻¹)*R = R+2 := by rw [add_mul,mul_assoc,inv_mul_cancel₀ hR0.ne']; ring
      _ ≤ _ := by linarith
