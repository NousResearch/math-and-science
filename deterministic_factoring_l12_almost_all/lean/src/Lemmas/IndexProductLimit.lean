import Lemmas.CuspSubtraction
import Lemmas.CuspNormalizedBranchSeries
open UpperHalfPlane ModularForm Filter Polynomial
open scoped ModularForm MatrixGroups Topology
namespace V7
noncomputable section
local notation "Q" => fun z : ℍ => Function.Periodic.qParam 1 z
lemma indexJPlead : Tendsto (fun z : ℍ => Q z * jp z) atImInfty (𝓝 1) := by
  obtain ⟨u,hu,hs⟩ := cuspNormalizedDeltaSeries
  have h0 := discriminant_qExpansion_coeff_one
  rw [← hu] at h0
  have h1 : (CuspSeries (u : PowerSeries CuspCoeff)).coeff 0 = 1 := by simpa only [PowerSeries.coeff_succ_X_mul] using h0
  have hd := tendsto_atImInfty_of_hasSum_qExpansion (h:=1) (by norm_num) (fun z => (hs z).1)
  rw [h1] at hd
  have he := ModularFormClass.tendsto_atImInfty E₄ (by norm_num : (0:ℝ)<1) one_mem_strictPeriods_SL
  rw [EisensteinSeries.E_qExpansion_coeff_zero (k:=4) (by decide) (by decide)] at he
  have H := (he.pow 3).div hd one_ne_zero
  simpa only [one_pow, div_one] using H.congr (fun z => by change E₄ z ^ 3 / (discriminant z / Q z) = Q z * jp z;rw [cuspJPQuotient,div_div_eq_mul_div];ring)
lemma indexBHtendsto (p:ℕ) (hp:0<p) (i : Fin (p+1)) : Tendsto (cuspBranchH hp i) atImInfty atImInfty := by
  rw [atImInfty, tendsto_comap_iff]
  have h : Tendsto UpperHalfPlane.im (comap UpperHalfPlane.im atTop) atTop := tendsto_comap
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  by_cases hi : i.val=p
  · convert h.const_mul_atTop hp' using 1
    funext z; change (branch p i z).im = _; simp [branch,hi,Complex.mul_im]
  · convert h.atTop_div_const hp' using 1
    funext z; change (branch p i z).im = _; simp [branch,hi,Complex.div_im,Complex.normSq_natCast];field_simp
lemma indexQlast (p:ℕ) (hp:0<p) (z:ℍ) : Q (cuspBranchH hp (Fin.last p) z) = (Q z)^p := by
  simp only [Function.Periodic.qParam,cuspBHLast,Complex.ofReal_one,div_one,←Complex.exp_nat_mul]; congr 1;ring
lemma indexQcast (p:ℕ) (hp:0<p) (i:Fin p) (z:ℍ) : (Q (cuspBranchH hp i.castSucc z))^p = Q z := by
  simp only [Function.Periodic.qParam,cuspBHCast,Complex.ofReal_one,div_one,← Complex.exp_nat_mul]
  have hp' : (p:ℂ)≠0 := by exact_mod_cast hp.ne'
  rw [show (p:ℂ)*(2*Real.pi*Complex.I*((z+i.val)/p)) = 2*Real.pi*Complex.I*z + (i.val:ℂ)*(2*Real.pi*Complex.I) by field_simp,Complex.exp_add, Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow,mul_one]
lemma indexProductLimit (p:ℕ) (hp : 3<p) (F : Polynomial R6) (hF : FProduct p F) : Tendsto (fun z:ℍ => (Q z)^(2*p)*F.eval₂ rc (jp z)) atImInfty (𝓝 (-1)) := by
  have hpos : 0<p := by omega
  let B := cuspBranchH hpos
  have hq := qParam_tendsto_atImInfty (by norm_num : (0:ℝ)<1)
  have hqm : Tendsto (fun z : ℍ => (Q z)^(p-1)) atImInfty (𝓝 0) := by simpa [zero_pow (show p-1 ≠ 0 by omega)] using hq.pow (p-1)
  have hqj := indexJPlead
  have hfr (i : Fin p) : Tendsto (fun z:ℍ => Q z*(jp z - jp (B i.castSucc z))) atImInfty (𝓝 1) := by
    have hb := indexBHtendsto p hpos i.castSucc
    have h := hqj.sub ((hqm.comp hb).mul (hqj.comp hb))
    simpa only [zero_mul,sub_zero] using h.congr (fun z => by change Q z*jp z - Q (B i.castSucc z)^(p-1)*(Q (B i.castSucc z)*jp (B i.castSucc z)) = _;rw [←mul_assoc, ←pow_succ, Nat.sub_add_cancel hpos,indexQcast];ring)
  have hex : Tendsto (fun z:ℍ => (Q z)^p*(jp z - jp (B (Fin.last p) z))) atImInfty (𝓝 (-1)) := by
    have H := (hqm.mul hqj).sub (hqj.comp (indexBHtendsto p hpos (Fin.last p)))
    simpa only [zero_mul,zero_sub] using H.congr (fun z => by change Q z^(p-1)*(Q z*jp z) - Q (B (Fin.last p) z)*jp (B (Fin.last p) z) = _; rw [←mul_assoc,←pow_succ,Nat.sub_add_cancel hpos,indexQlast];ring)
  have H := (tendsto_finsetProd Finset.univ (fun i _ => hfr i)).mul hex
  simpa only [Finset.prod_const_one,one_mul] using H.congr (fun z => by change (∏ i:Fin p, Q z*(jp z-jp (B i.castSucc z))) * ((Q z)^p*(jp z-jp (B (Fin.last p) z))) = _; rw [hF z z.im_pos,Fin.prod_univ_castSucc,Finset.prod_mul_distrib];simp only [Finset.prod_const, Finset.card_univ,Fintype.card_fin];change _ = (Q z)^(2*p)*((∏ i: Fin p, (jp z-jp (B i.castSucc z)))*(jp z-jp (B (Fin.last p) z)));rw [two_mul,pow_add];ring)
end
end V7
