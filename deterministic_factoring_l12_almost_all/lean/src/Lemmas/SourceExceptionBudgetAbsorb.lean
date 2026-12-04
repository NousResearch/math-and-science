import Lemmas.SourceExceptionBudgetCutoff
open Real
namespace V7
lemma exceptionPPBudget {X : ℕ} (hX : 16 ≤ X) (A : ℝ) : √(X:ℝ)*log X*scale X A ≤ exp ((A^2+1)*log (4*(A^2+1)))*(X:ℝ) := by
  let L := log (X:ℝ)
  let l := log L
  let c := A^2+1
  have hc : 0<c := by dsimp [c]; positivity
  have hL : 1 ≤ L := (exceptionDyadicLogs (N:=X/2) hX le_rfl).1
  have hL' : 0<L := by linarith
  have hl : 0≤l := log_nonneg hL
  have hX' : 0 < (X:ℝ) := by positivity
  have ham : A*(√L*√l) ≤ L/4 + A^2*l := by nlinarith only [sq_nonneg (√L/2-A*√l),sq_sqrt hL'.le,sq_sqrt hl,show (A*√l)^2=A^2*l by rw [mul_pow,sq_sqrt hl]]
  have hlog := log_le_sub_one_of_pos (div_pos hL' (by positivity : 0<4*c))
  rw [log_div hL'.ne' (by positivity)] at hlog
  have hab : c*l ≤ L/4+c*log (4*c) := by
    have H := mul_le_mul_of_nonneg_left hlog hc.le
    have he : c*(L/(4*c)-1) = L/4-c := by field_simp
    rw [he] at H;dsimp [l];linarith
  have hsqrt : √(X:ℝ)=exp (L/2) := by rw [sqrt_eq_rpow,rpow_def_of_pos hX'];congr 1;dsimp [L];ring
  have hel : exp l=L := exp_log hL'
  have heL : exp L=(X:ℝ) := exp_log hX'
  rw [exceptionScale_eq,hsqrt]
  change exp (L/2)*L*exp (A*(√L*√l)) ≤ exp (c*log (4*c))*(X:ℝ)
  calc
    _ = exp (L/2 + l + A*(√L*√l)) := by rw [exp_add,exp_add,hel]
    _ ≤ exp (c*log (4*c)+L) := by apply exp_le_exp.mpr;dsimp [c] at hab ⊢;linarith
    _ = _ := by rw [exp_add,heL]
lemma exceptionLogPow {X : ℕ} (hX : 16 ≤ X) (d : ℕ) : (log (X:ℝ))^d ≤ scale X d := by
  let L := log (X:ℝ)
  have hL : 1≤L := (exceptionDyadicLogs (N:=X/2) hX le_rfl).1
  have hL' : 0<L := by linarith
  have hl := log_nonneg hL
  have H := sqrt_le_sqrt (show log L ≤ L by linarith [log_le_sub_one_of_pos hL'])
  have hh : log L ≤ √L*√(log L) := by simpa [mul_self_sqrt hl] using mul_le_mul_of_nonneg_right H (sqrt_nonneg (log L))
  rw [exceptionScale_eq]
  change L^d ≤ exp ((d:ℝ)*(√L*√(log L)))
  calc
    _ = exp ((d:ℝ)*log L) := by rw [exp_nat_mul,exp_log hL']
    _ ≤ _ := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
lemma exceptionScale_mul (X : ℕ) (u v : ℝ) : scale X u*scale X v = scale X (u+v) := by simp only [exceptionScale_eq,←exp_add];ring_nf
lemma exceptionBudgetAt {A : ℝ} (hA : 0 ≤ A) (d : ℕ) {D X N : ℕ} (hD : 8*(3*A+(d:ℝ)+3) ≤ (D:ℝ)) (hX : 16 ≤ X) (hN : X/2 ≤ N) :
  √(X:ℝ)*log X + (X:ℝ)*(cutoff D N:ℝ)^(-(1/3):ℝ) + (X:ℝ)*(log X)^d*scale X 3/(cutoff D N:ℝ) ≤ (exp ((A^2+1)*log (4*(A^2+1)))+2)*X/scale X A := by
  let U : ℝ := cutoff D N
  have hU : 0<U := by dsimp [U,cutoff];positivity
  have hS (c:ℝ) : 0 < scale X c := exp_pos _
  have h1 := exceptionPPBudget hX A
  have hc := sourceExceptionBudgetCutoff hX hN (B:=3*A) (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) d] : 8*(3*A) ≤ (D:ℝ))
  have hb : U^(-(1/3):ℝ) ≤ (scale X A)⁻¹ := by
    apply (rpow_le_rpow_of_nonpos (hS _) hc (by norm_num : -(1/3:ℝ)≤0)).trans_eq
    rw [exceptionScale_eq,exceptionScale_eq,←exp_mul,←exp_neg];congr 1;ring
  have h2 : (X:ℝ)*U^(-(1/3):ℝ)*scale X A ≤ X := by
    simpa [mul_assoc,(hS A).ne'] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg X)) (hS A).le
  have hp := exceptionLogPow hX d
  have h3' : (log (X:ℝ))^d * scale X 3 * scale X A ≤ U := calc
    _ ≤ scale X d * scale X 3 * scale X A := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (hS _).le) (hS _).le
    _ = scale X ((d:ℝ)+3+A) := by rw [exceptionScale_mul,exceptionScale_mul]
    _ ≤ U := sourceExceptionBudgetCutoff hX hN (by positivity) (by linarith)
  have h3 : ((X:ℝ)*(log X)^d*scale X 3/U)*scale X A ≤ X := by
    rw [div_mul_eq_mul_div];apply (div_le_iff₀ hU).mpr
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left h3' (Nat.cast_nonneg X)
  apply (le_div_iff₀ (hS _)).mpr
  change (√(X:ℝ)*log X + (X:ℝ)*U^(-(1/3):ℝ) + (X:ℝ)*(log X)^d*scale X 3/U)*scale X A ≤ _
  linarith only [h1,h2,h3]
/-- The actual uniform dyadic budget for all three errors, without peeling any finite range. -/
theorem sourceExceptionBudgetAbsorb (A : ℝ) (hA : 0 ≤ A) (d : ℕ) : ∃ (D : ℕ) (K : ℝ), 0 < K ∧ ∀ (X N : ℕ), 16 ≤ X → X/2 ≤ N → √(X:ℝ)*log X + (X:ℝ)*(cutoff D N:ℝ)^(-(1/3):ℝ) + (X:ℝ)*(log X)^d*scale X 3/(cutoff D N:ℝ) ≤ K*X/scale X A := by
  obtain ⟨D,hD⟩ := exists_nat_ge (8*(3*A+(d:ℝ)+3))
  exact ⟨D,_,by positivity,fun _ _ hX hN => exceptionBudgetAt hA d hD hX hN⟩
end V7
