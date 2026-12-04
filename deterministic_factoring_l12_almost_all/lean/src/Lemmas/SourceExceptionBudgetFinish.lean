import Lemmas.SourceExceptionBudgetParameters
import Lemmas.SamplerFailureBudget
open Real
namespace V7
private lemma natPPSize {X : ℕ} (hX : 16 ≤ X) : (X.sqrt:ℝ)*X.size ≤ 3*(√(X:ℝ)*log X) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.size_pos.mpr (by omega : 0<X)).ne'
  have he : 2^k ≤ X := Nat.lt_size.mp (by omega)
  have he' : (2:ℝ)^k ≤ X := by exact_mod_cast he
  have hl := log_le_log (by positivity) he'
  rw [log_pow] at hl
  have hL := (exceptionDyadicLogs (N:=X/2) hX le_rfl).1
  have hsize : (X.size:ℝ) ≤ 3*log X := by rw [hk,Nat.cast_succ];nlinarith only [hl,hL,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (show 0≤log 2-1/2 by linarith [log_two_gt_d9])]
  have hsq : (X.sqrt:ℝ) ≤ √(X:ℝ) := le_sqrt_of_sq_le (by exact_mod_cast (show X.sqrt^2≤X by simpa [pow_two] using Nat.sqrt_le X))
  exact (mul_le_mul hsq hsize (by positivity) (by positivity)).trans_eq (by ring)
private lemma weightSampler {X U : ℕ} (hX : 16≤X) (L : ℝ) :
  28800*L^2*X*(log X)^6*scale X 3/U * (⌈exp 1*(log X)^5⌉₊:ℝ) * (1+log X) ≤ (230400*L^2)*((X:ℝ)*(log X)^12*scale X 3/U) := by
  have h1 := (exceptionDyadicLogs (N:=X/2) hX le_rfl).1
  have hl := log_natCast_nonneg X
  have hpow : 1 ≤ (log (X:ℝ))^5 := one_le_pow₀ h1
  have hceil := (Nat.ceil_lt_add_one (show 0≤exp 1*(log (X:ℝ))^5 by positivity)).le
  have hH : (⌈exp 1*(log (X:ℝ))^5⌉₊:ℝ) ≤ 4*(log X)^5 := by nlinarith only [hceil,hpow,mul_le_mul_of_nonneg_right (show exp 1≤3 by linarith [exp_one_lt_d9]) (pow_nonneg hl 5)]
  have hscale : 0 ≤ scale X 3 := (exp_pos _).le
  calc
    _ ≤ 28800*L^2*X*(log X)^6*scale X 3/U * (4*(log X)^5) * (2*log X) := mul_le_mul (mul_le_mul_of_nonneg_left hH (by positivity)) (by linarith only [h1]) (by positivity) (by positivity)
    _ = _ := by ring
set_option maxHeartbeats 1500000 in
/-- The actual source bound for every failure set, conditional only on the marked-fiber theorem. -/
theorem sourceExceptionBudgetFinish (hs : Spectral) (A : ℝ) (hA : 0≤A) (p₀ : ℕ) (mark : ∀ (p : ℕ) [Fact p.Prime], p₀≤p → good p → ∀ v : ZMod p, ¬IsSquare v → ∃ a∈({1,v}:Finset (ZMod p)), (p:ℝ)/scale p 3 ≤ ((fiber p a).card:ℝ)) :
  ∃ (D : ℕ) (C : ℝ), 0<C ∧ ∀ (X : ℕ) (S : Finset ℕ), 16≤X → (∀ N∈S, X/2≤N ∧ N≤X ∧ ¬N.Prime ∧ search D N=0) → (S.card:ℝ) ≤ C*X/scale X A := by
  classical
  obtain ⟨P₀,Pbound⟩ := smoothWindows hs
  obtain ⟨K,L,hK,hL,H⟩ := samplerFailureBudget hs
  obtain ⟨D,hD⟩ := exists_nat_ge (800 + p₀ + P₀ + 2*(2400*K)^2 + 800*L^2 + 8*(3*A+12+3))
  have d0 : 800 ≤ D := by exact_mod_cast (show (800:ℝ)≤D by nlinarith [Nat.cast_nonneg (α:=ℝ) p₀,Nat.cast_nonneg (α:=ℝ) P₀,sq_nonneg (2400*K),sq_nonneg L])
  have d1a : (p₀:ℝ) ≤ D := by nlinarith [Nat.cast_nonneg (α:=ℝ) P₀,sq_nonneg (2400*K),sq_nonneg L]
  have d1b : (P₀:ℝ) ≤ D := by nlinarith [Nat.cast_nonneg (α:=ℝ) p₀,sq_nonneg (2400*K),sq_nonneg L]
  have d1 : p₀≤D ∧ P₀≤D := ⟨by exact_mod_cast d1a,by exact_mod_cast d1b⟩
  have d2 : 2*(2400*K)^2 ≤ (D:ℝ) ∧ 800*L^2 ≤ (D:ℝ) ∧ 8*(3*A+12+3) ≤ (D:ℝ) := by
    refine ⟨?_,?_,?_⟩ <;> nlinarith [Nat.cast_nonneg (α:=ℝ) p₀,Nat.cast_nonneg (α:=ℝ) P₀,sq_nonneg (2400*K),sq_nonneg L]
  let G := (1-(2:ℝ)^(-(1/3):ℝ))⁻¹
  let W := 3+|G|+230400*L^2
  let C := exp ((A^2+1)*log (4*(A^2+1)))+2
  have hw : 0<W := by dsimp [W];positivity
  have hc : 0<C := by dsimp [C];positivity
  refine ⟨D,W*C,mul_pos hw hc,?_⟩
  intro X S hX hS
  have hspos (c:ℝ) : 0<scale X c := exp_pos _
  rcases S.eq_empty_or_nonempty with rfl|⟨N₀,h₀⟩
  · simp only [Finset.card_empty,Nat.cast_zero];positivity [hspos A]
  obtain ⟨hn₀,hnx₀,hnp₀,hf₀⟩ := hS N₀ h₀
  let U := cutoff D (X/2)
  let Z := (log (X:ℝ))^5
  have packet := sourceExceptionBudgetParameters hX hn₀ hnx₀ hnp₀ hf₀ hK.le d0 d2.1 d2.2.1
  obtain ⟨hu,h4u,hZ,_,hZX,hY,hY1,_,hHU,_⟩ := packet
  have hdU : D ≤ U := (Nat.lt_two_pow_self.le).trans (exceptionCutoff_base hX)
  have ds : (800:ℝ)≤D := by exact_mod_cast d0
  have hlX := (exceptionFailForcesSize hX hn₀ hnx₀ hnp₀ hf₀).2
  have hl : 400 ≤ log (X:ℝ) := by linarith only [ds,hlX]
  have hsc : 17 ≤ scale X 3 := by
    have hb := exceptionLogPow hX 3
    have hh := pow_le_pow_right₀ (show 1≤log (X:ℝ) by linarith only [hl]) (by decide : 1≤3)
    norm_num at hh hb;linarith only [hl,hh,hb]
  have h6 : scale X 6 ≤ (U:ℝ) := sourceExceptionBudgetCutoff hX le_rfl (by norm_num) (by norm_num;omega)
  have h3 : 16*scale X 3+1 ≤ (U:ℝ) := by
    have he := exceptionScale_mul X 3 3
    norm_num at he
    nlinarith only [he,h6,mul_nonneg (show 0 ≤ scale X 3-17 by linarith only [hsc]) (hspos 3).le,hsc]
  have h2 : scale X 2 ≤ (U:ℝ) := sourceExceptionBudgetCutoff hX le_rfl (by norm_num) (by norm_num;omega)
  have H' := H X U D Z S hX h4u hu hHU hZ hZX hY hY1 h3 h2 (fun p hp => Pbound _ (d1.2.trans (hdU.trans hp))) (fun p _ hp _ hg => mark p (d1.1.trans (hdU.trans hp.le)) hg) (by
    intro N hN;obtain ⟨hn,hnx,hnp,hf⟩ := hS N hN
    exact ⟨by omega,hnx,hnp,hf,exceptionLoopHeight hX hn (by linarith only [hl]),exceptionCutoff_mono _ hn⟩)
  let a := √(X:ℝ)*log X
  let b := (X:ℝ)*(U:ℝ)^(-(1/3):ℝ)
  let c := (X:ℝ)*(log X)^12*scale X 3/U
  have ha : 0≤a := by dsimp [a];positivity
  have hb : 0≤b := by dsimp [b];positivity
  have hcl : 0≤c := by dsimp [c];positivity [hspos 3]
  have he : (S.card:ℝ) ≤ 3*a+b*G+(230400*L^2)*c := by
    exact H'.trans (add_le_add (add_le_add (natPPSize hX) le_rfl) (weightSampler (U:=U) hX L))
  have hw1 : 3≤W := by dsimp [W];nlinarith only [abs_nonneg G,sq_nonneg L]
  have hw2 : G≤W := by dsimp [W];nlinarith only [le_abs_self G,sq_nonneg L]
  have hw3 : 230400*L^2≤W := by dsimp [W];linarith only [abs_nonneg G]
  have total : (S.card:ℝ) ≤ W*(a+b+c) := by linarith only [he,mul_le_mul_of_nonneg_right hw1 ha,mul_le_mul_of_nonneg_right hw2 hb,mul_le_mul_of_nonneg_right hw3 hcl]
  have hh : a+b+c ≤ C*X/scale X A := exceptionBudgetAt hA 12 (by simpa using d2.2.2) hX le_rfl
  exact total.trans ((mul_le_mul_of_nonneg_left hh hw.le).trans_eq (by ring))
end V7
