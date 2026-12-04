import Mathlib
namespace RendezvousKSets
noncomputable def pivotFraction : ℝ := (5-Real.sqrt 19)/3
noncomputable def unitCoeff : ℝ := (8-Real.sqrt 19)/18
noncomputable def growthPrice (k n : ℕ) : ℝ := unitCoeff*(n:ℝ)^2 + (3/2:ℝ)*k*n + (3/2:ℝ)*(k:ℝ)^2

theorem pivot_constants : 0 ≤ pivotFraction ∧ pivotFraction ≤ 1/3 ∧ 0 ≤ unitCoeff ∧ 1/2-2*unitCoeff ≤ pivotFraction ∧ (1+pivotFraction)/2 = 3*unitCoeff ∧ (1+(1-pivotFraction)^2)/2 = 4*unitCoeff := by
  have h := Real.sq_sqrt (by norm_num : 0 ≤ (19:ℝ))
  have hp := Real.sqrt_nonneg (19:ℝ)
  have hlo : (4:ℝ) ≤ Real.sqrt 19 := by nlinarith
  have hhi : Real.sqrt 19 ≤ (9/2:ℝ) := by nlinarith
  unfold pivotFraction unitCoeff
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

theorem two_choose_real (j : ℕ) : (j.choose 2 : ℝ) ≤ (j:ℝ)^2/2 := by
  rw [Nat.choose_two_right]; apply le_trans Nat.cast_div_le; push_cast
  have h : ((j-1:ℕ):ℝ) ≤ (j:ℝ) := by exact_mod_cast Nat.sub_le j 1
  nlinarith [mul_nonneg (by positivity : 0 ≤ (j:ℝ)) (sub_nonneg.mpr h)]

theorem growth_cost {n k s d D : ℕ} (hk : 3 ≤ k) (hs : s < k) (hd : d = ⌈pivotFraction*(n:ℝ)⌉₊) (hD : d ≤ D) (hDn : D ≤ n) :
  let C := (s+2).choose 2 + n
  (D ≤ s+3 → ((C + n.choose 2 : ℕ):ℝ) ≤ 2*growthPrice k n) ∧
  ((C + (n*d+1)/2 + n.choose 2 : ℕ):ℝ) ≤ 3*growthPrice k n ∧
  ((C + (n-(D-s-2)+2).choose 2 + n.choose 2 : ℕ):ℝ) ≤ 4*growthPrice k n := by
  obtain ⟨gp,gu,cp,bal,eq3,eq4⟩ := pivot_constants
  have nn : (0:ℝ) ≤ n := by positivity
  have kn : (3:ℝ) ≤ k := by exact_mod_cast hk
  have prep : ((s+2).choose 2 : ℝ) ≤ 2*(k:ℝ)^2 := by
    have hb : ((s+2:ℕ):ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast (show s+2 ≤ 2*k by omega)
    have powb := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (s+2:ℕ)) hb 2
    nlinarith only [two_choose_real (s+2),powb]
  have ss : (s:ℝ)+3 ≤ 2*(k:ℝ) := by exact_mod_cast (show s+3 ≤ 2*k by omega)
  have lo : pivotFraction*(n:ℝ) ≤ d := hd ▸ Nat.le_ceil _
  have hi : (d:ℝ) ≤ pivotFraction*n+1 := hd ▸ (Nat.ceil_lt_add_one (mul_nonneg gp nn)).le
  have knn : (n:ℝ) ≤ (k:ℝ)*n := by nlinarith [mul_nonneg (by linarith : 0 ≤ (k:ℝ)-1) nn]
  have posk : (0:ℝ) ≤ k := by positivity
  have poskn := mul_nonneg posk nn
  have gN : pivotFraction*(n:ℝ) ≤ D := lo.trans (by exact_mod_cast hD)
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro small
    have dd : (D:ℝ) ≤ (s:ℝ)+3 := by exact_mod_cast small
    have abs := mul_le_mul_of_nonneg_right (gN.trans (dd.trans ss)) nn
    have ab := mul_le_mul_of_nonneg_right bal (sq_nonneg (n:ℝ))
    push_cast; unfold growthPrice; nlinarith only [abs, ab,prep,two_choose_real n,knn,sq_nonneg (k:ℝ)]
  · have t : (((n*d+1)/2:ℕ):ℝ) ≤ (n*(d:ℝ)+1)/2 := by exact_mod_cast (Nat.cast_div_le (m:=n*d+1) (n:=2) (α:=ℝ))
    have dn := mul_le_mul_of_nonneg_left hi nn
    have e := congrArg (fun z : ℝ => z*(n:ℝ)^2) eq3
    push_cast; unfold growthPrice; nlinarith only [prep, t, dn,e,two_choose_real n, knn,poskn,kn,sq_nonneg ((k:ℝ)-1)]
  · let j := n-(D-s-2)+2
    have je : j + D ≤ n + s + 4 := by dsimp [j]; omega
    have je' : (j:ℝ)+D ≤ (n:ℝ)+s+4 := by exact_mod_cast je
    have sk : (s:ℝ)+4 ≤ 2*(k:ℝ) := by exact_mod_cast (show s+4 ≤ 2*k by omega)
    have ub : (j:ℝ) ≤ (1-pivotFraction)*n+2*(k:ℝ) := by linarith
    have sq := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ j) ub 2
    have cross := mul_nonneg (mul_nonneg gp nn) posk
    have e := congrArg (fun z : ℝ => z*(n:ℝ)^2) eq4
    change (((s+2).choose 2+n+j.choose 2+n.choose 2:ℕ):ℝ) ≤ _
    push_cast; unfold growthPrice; nlinarith only [e,sq,cross,two_choose_real j,two_choose_real n,prep,knn,poskn,sq_nonneg (k:ℝ)]
end RendezvousKSets
