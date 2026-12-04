import Lemmas.CuspPoleDescent
open UpperHalfPlane ModularForm
open scoped ModularForm MatrixGroups Manifold
namespace V7
noncomputable section
private lemma qseries_zero_aux (c : ℕ → ℂ) (hs : ∀ z : ℍ, HasSum (fun k => c k * Function.Periodic.qParam 1 z ^ k) 0) : ∀ n, c n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have ht (z : ℍ) : HasSum (fun k => c (k+n) • Function.Periodic.qParam 1 z ^ k) 0 := by
      let q := Function.Periodic.qParam 1 z
      have hq : q ≠ 0 := Function.Periodic.qParam_ne_zero _
      have htail := (hasSum_nat_add_iff' n).mpr (hs z)
      have hsum : ∑ i ∈ Finset.range n, c i * q^i = 0 := Finset.sum_eq_zero (fun i hi => by rw [ih i (Finset.mem_range.mp hi),zero_mul])
      change HasSum (fun k => c (k+n)*q^(k+n)) (0 - ∑ i ∈ Finset.range n, c i*q^i) at htail
      rw [hsum,sub_zero] at htail
      have hdiv := htail.div_const (q^n)
      rw [zero_div] at hdiv
      apply hdiv.congr_fun
      intro k
      change c (k+n)*q^k = c (k+n)*q^(k+n)/q^n
      rw [pow_add]; field_simp
    have hl := tendsto_atImInfty_of_hasSum_qExpansion (h:=1) (c:= fun k => c (k+n)) (f:=fun _ => 0) (by norm_num) ht
    have hlim : Filter.Tendsto (fun _ : ℍ => (0:ℂ)) atImInfty (nhds 0) := tendsto_const_nhds
    simpa using tendsto_nhds_unique hl hlim
private lemma clearedForm (n : ℕ) (H : ℍ → ℂ) (hh : MDiff H) (hi : ∀ (γ : SL(2,ℤ)) (z:ℍ), H (γ • z) = H z) (hb : IsBoundedAtImInfty (fun z => H z * discriminant z ^ n)) : ∃ f : ModularForm 𝒮ℒ (12 * (n:ℤ)), ⇑f = fun z => H z * discriminant z ^ n := by
  let D₀ : ModularForm 𝒮ℒ 12 := CuspForm.discriminant
  let D : ModularForm 𝒮ℒ (12*(n:ℤ)) := (D₀.pow n).mcast (by ring)
  let K := fun z => H z * D z
  have hinv (γ) (hγ : γ ∈ 𝒮ℒ) : K ∣[(12*(n:ℤ))] γ = K := by
    obtain ⟨g,rfl⟩ := hγ
    funext z
    change (K ∣[(12*(n:ℤ))] g) z = K z
    rw [ModularForm.SL_slash_apply]; change (H (g • z) * D (g • z)) * _ = H z * D z
    rw [hi,mul_assoc]
    congr 1
    have h := congrFun (SlashInvariantFormClass.slash_action_eq D ((Matrix.SpecialLinearGroup.mapGL ℝ) g) ⟨g,rfl⟩) z
    change (⇑D ∣[(12*(n:ℤ))] g) z = D z at h
    simpa only [ModularForm.SL_slash_apply] using h
  have hD : ⇑D = ⇑D₀ ^ n := (ModularForm.coe_mcast ..).trans (ModularForm.coe_pow ..)
  have he : K = fun z => H z * discriminant z ^ n := by simp only [K,hD,Pi.pow_apply]; rfl
  have hK : IsBoundedAtImInfty K := he ▸ hb
  let f : ModularForm 𝒮ℒ (12*(n:ℤ)) := {
    toFun := K
    slash_action_eq' := hinv
    holo' := hh.mul D.holo'
    bdd_at_cusps' := by
      intro c hc
      obtain ⟨g,rfl⟩ := isCusp_SL2Z_iff'.mp hc
      rw [OnePoint.isBoundedAt_iff rfl,hinv _ ⟨g,rfl⟩]; exact hK }
  exact ⟨f,he⟩
/-- A holomorphic invariant with an R6 Fourier expansion after clearing its pole is a polynomial in the actual lattice j. -/
theorem cuspWeightZero (n : ℕ) (H : ℍ → ℂ) (hh : MDiff H) (hi : ∀ (γ : SL(2,ℤ)) (z:ℍ), H (γ • z) = H z) (c : ℕ → R6) (hs : ∀ z : ℍ, HasSum (fun k => rc (c k) * Function.Periodic.qParam 1 z ^ k) (H z * discriminant z ^ n)) : ∃ P : Polynomial R6, ∀ z : ℍ, P.eval₂ rc (jp z) = H z := by
  have hb := UpperHalfPlane.isBoundedAtImInfty_of_hasSum_qExpansion (h:=1) (f:=fun z => H z * discriminant z ^ n) (c:=fun k => rc (c k)) (by norm_num) hs
  obtain ⟨f,hf⟩ := clearedForm n H hh hi hb
  have hc : ∀ k, rc (c k) = PowerSeries.coeff k (qExpansion 1 f) := by
    apply fun k => sub_eq_zero.mp ?_
    apply qseries_zero_aux (fun m => rc (c m) - PowerSeries.coeff m (qExpansion 1 f)) _ k
    intro z
    have h := (hs z).sub (ModularForm.hasSum_qExpansion f (by norm_num) one_mem_strictPeriods_SL z)
    simpa only [←sub_mul,congrFun hf z, sub_self] using h
  let t : PowerSeries CuspCoeff := PowerSeries.mk (fun k => ⟨rc (c k),c k,rfl⟩)
  have ht : CuspSeries t = qExpansion 1 f := by ext k; rw [PowerSeries.coeff_map,PowerSeries.coeff_mk]; exact hc k
  obtain ⟨P,hP⟩ := cuspPoleDescent n f ⟨t,ht⟩
  refine ⟨P,fun z => ?_⟩
  rw [hP,congrFun hf z]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ (discriminant_ne_zero z))
end
end V7
