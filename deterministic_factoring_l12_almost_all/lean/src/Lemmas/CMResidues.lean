import Lemmas.IndexPrimeProducts
import Lemmas.SmoothWindows
import Lemmas.CMResidueFamily
import Lemmas.CMHighSeparation
import Lemmas.CMSplitParameters
import Lemmas.CMSplitPrimeRoot
open Real Filter
namespace V7
theorem cmResidues (hs : Spectral) : ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p → ∀ h ∈ window p, ∃ S : Finset (ZMod p), sqrt p / (90 * log p) - 4 ≤ (S.card : ℝ) ∧ ∀ j ∈ S, j ≠ 0 ∧ j ≠ 1728 ∧ ∃ a b : ZMod p, disc a b ≠ 0 ∧ jInv a b = j ∧ (hasse p a b)^2 = ((p : ZMod p)+1-h)^2 := by
  classical
  obtain ⟨K,hK,hmass⟩ := cmSplitMass hs
  obtain ⟨p₀,h₀⟩ := eventually_atTop.mp (cmSplitParameters K hK)
  refine ⟨max p₀ 5,?_⟩; intro p _ hp h hh
  have hp5 : 5 ≤ p := le_trans (le_max_right _ _) hp
  have hpR : (5:ℝ) ≤ p := by exact_mod_cast hp5
  let Y := sqrt (p:ℝ)/6
  obtain ⟨hY,hY',hE⟩ := h₀ p (le_trans (le_max_left _ _) hp)
  change 1728 ≤ Y at hY'
  have hy : 0<Y := by linarith
  let t : ℤ := (p:ℤ)+1-h
  let d : ℤ := t^2-4*p
  have ht : |(t:ℝ)| < sqrt p := by simpa [t] using (Finset.mem_filter.mp hh).2.2.2.1
  have ht0 : t≠0 := by have H := (Finset.mem_filter.mp hh).2.2.1;dsimp [t];omega
  have hsq : (t:ℝ)^2 < p := by simpa only [sq_abs,sq_sqrt (Nat.cast_nonneg p)] using (sq_lt_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mpr ht
  have hd : d<0 := by
    have hi : t^2 < (p:ℤ) := by exact_mod_cast hsq
    dsimp [d];omega
  have hM : 4*d.natAbs ≤ 16*p := by
    have hn := Int.natCast_natAbs d
    rw [abs_of_neg hd] at hn
    have h' : (d.natAbs:ℤ) ≤ 4*p := by dsimp [d] at hn;nlinarith [sq_nonneg t]
    have hh' : d.natAbs ≤ 4*p := by exact_mod_cast h'
    omega
  have htmod : (t:ZMod p)≠0 := by
    intro H;have hD := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp H)
    have hb := Nat.le_of_dvd (Int.natAbs_pos.mpr ht0) hD
    simp only [Int.natAbs_natCast] at hb
    have hbi : (p:ℤ)≤(t.natAbs:ℤ) := by exact_mod_cast hb
    rw [Int.natCast_natAbs] at hbi
    have hbr : (p:ℝ) ≤ |(t:ℝ)| := by exact_mod_cast hbi
    have sl : sqrt (p:ℝ)<p := (sqrt_lt' (by linarith)).mpr (by nlinarith [mul_nonneg (show 0≤(p:ℝ)-5 by linarith) (Nat.cast_nonneg (α:=ℝ) p)])
    linarith
  let L := cmSplitSet d Y
  have hL (r:ℕ) (hr:r∈L) : 0 < r ∧ r < p ∧ (r:ℝ) < sqrt (4*(p:ℝ)-(t:ℝ)^2)/2 ∧ ∃ a : ZMod r, a^2-(t:ZMod r)*a+p=0 := by
    obtain ⟨hrS,hj⟩ := Finset.mem_filter.mp hr
    obtain ⟨hran,hrp,hodd⟩ := Finset.mem_filter.mp hrS
    have hceil : r ≤ ⌈exp 1*Y⌉₊ := by have := Finset.mem_range.mp hran;omega
    have hrR : (r:ℝ)<3*Y+1 := by
      have H := Nat.ceil_lt_add_one (mul_nonneg (exp_pos 1).le hy.le)
      have H1 : (r:ℝ) ≤ ⌈exp 1*Y⌉₊ := by exact_mod_cast hceil
      linarith [mul_le_mul_of_nonneg_right (show exp 1≤3 by linarith [exp_one_lt_d9]) hy.le]
    have hpEq : (p:ℝ)=36*Y^2 := by dsimp [Y];rw [div_pow,sq_sqrt (by positivity)];ring
    have hrest : (r:ℝ)<4*Y := by linarith
    have hB : 0 ≤ (r:ℝ) := by positivity
    have hrp' : (r:ℝ)<p := by nlinarith [mul_nonneg (sub_nonneg.mpr (le_trans (by norm_num : (1:ℝ)≤1728) hY')) hy.le]
    refine ⟨hrp.pos,by exact_mod_cast hrp',?_,cmSplitPrimeRoot rfl hrp hodd hj⟩
    apply (lt_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    apply lt_sqrt_of_sq_lt
    nlinarith only [hsq,hpEq,(sq_lt_sq₀ hB (by positivity : 0≤4*Y)).mpr hrest]
  have hD : 0<4*(p:ℝ)-(t:ℝ)^2 := by linarith
  obtain ⟨F,C,hF,hC⟩ := cuspProducts p (by omega)
  obtain ⟨hm,f,hf,hpoly⟩ := indexPrimeProducts p (by omega) F C hF hC
  obtain ⟨S,hS,hspec⟩ := cmResidueFamily cmHighSeparation (by omega : 3<p) t htmod hD L hL F C hF hC f hm hf hpoly
  have mass := hmass d hd.ne Y hY (hE 1 (by decide) (by omega)) (hE _ (by have := Int.natAbs_pos.mpr hd.ne;omega) hM)
  have bound := Finset.sum_le_card_nsmul L (weight Y) (3*log p/Y) (fun r hr => cmSplitWeight hy (hL r hr).1 (hL r hr).2.1.le)
  rw [nsmul_eq_mul] at bound
  have H := (le_div_iff₀ hy).mp (show (1/4:ℝ)≤(L.card:ℝ)*(3*log p)/Y by rw [mul_div_assoc];exact mass.trans bound)
  refine ⟨S,?_,by simpa only [t,Int.cast_sub,Int.cast_add,Int.cast_one,Int.cast_natCast] using hspec⟩
  have hL' : (L.card:ℝ) ≤ (S.card:ℝ)+4 := by exact_mod_cast hS
  have lp : 0<log p := log_pos (by linarith)
  have HH : sqrt p / (90*log p) ≤ (L.card:ℝ) := by
    apply (div_le_iff₀ (by positivity)).mpr
    dsimp [Y] at H;nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) L.card) lp.le]
  linarith
end V7
