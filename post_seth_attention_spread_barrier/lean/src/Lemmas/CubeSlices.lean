import Lemmas.BlockDomain
import Lemmas.WitnessMoments
import Lemmas.WitnessMass
noncomputable def sbChar {m : ℕ} (I : Finset (Fin m)) (x : SBCube m) : ℝ := ∏ i ∈ I, if x i then (-1:ℝ) else 1
noncomputable def sbCoeff {m : ℕ} (ψ : SBCube m → ℝ) (I : Finset (Fin m)) : ℝ := (∑ x, ψ x * sbChar I x) / (2:ℝ)^m
private def setCube (m : ℕ) : Finset (Fin m) ≃ SBCube m where
  toFun T i := decide (i ∈ T)
  invFun x := Finset.univ.filter (fun i => x i = true)
  left_inv T := by ext; simp
  right_inv x := by funext i; simp
private theorem sliceRatio {m t : ℕ} (ht : t ≤ m) (J : Finset (Fin m)) :
  (∑ T ∈ Finset.univ.powersetCard t, (if J ⊆ T then (1:ℝ) else 0)) / (m.choose t:ℝ) = (t.choose J.card:ℝ) / (m.choose J.card:ℝ) := by
  have hj : J.card ≤ m := by simpa using J.card_le_univ
  have hp : (0:ℝ) < (m.choose t:ℝ) := by exact_mod_cast Nat.choose_pos ht
  have hq : (0:ℝ) < (m.choose J.card:ℝ) := by exact_mod_cast Nat.choose_pos hj
  by_cases h : J.card ≤ t
  · rw [Finset.sum_boole, Finset.card_filter_powersetCard_subset J _ _ (Finset.subset_univ _) h, Finset.card_univ, Fintype.card_fin]
    apply (div_eq_div_iff hp.ne' hq.ne').2
    exact_mod_cast (by simpa only [mul_comm] using (Nat.choose_mul (n:=m) h).symm : (m-J.card).choose (t-J.card)*m.choose J.card = t.choose J.card*m.choose t)
  · rw [Nat.choose_eq_zero_of_lt (by omega : t < J.card), Nat.cast_zero, zero_div]
    have he (T : Finset (Fin m)) (hT : T ∈ Finset.univ.powersetCard t) : ¬J ⊆ T := fun hsub => h ((Finset.card_le_card hsub).trans_eq (Finset.mem_powersetCard.mp hT).2)
    simp [Finset.sum_eq_zero (fun T hT => if_neg (he T hT) : ∀ T ∈ Finset.univ.powersetCard t, (if J ⊆ T then (1:ℝ) else 0) = 0)]
private theorem charExpand {m : ℕ} (I T : Finset (Fin m)) : sbChar I (setCube m T) = ∑ J ∈ I.powerset, (-2:ℝ)^J.card * (if J ⊆ T then 1 else 0) := by
  classical
  have he (i : Fin m) : (if setCube m T i then (-1:ℝ) else 1) = 1 + (if i ∈ T then -2 else 0) := by by_cases hi : i ∈ T <;> simp [setCube, hi] <;> norm_num
  simp only [sbChar, he, Finset.prod_one_add]
  apply Finset.sum_congr rfl; intro J _
  rw [Finset.prod_ite_zero]; change (if J ⊆ T then _ else _) = _; split <;> simp_all
private theorem sheetSum {m : ℕ} (f : Finset (Fin m) → ℝ) : ∑ T, f T = ∑ t ∈ Finset.range (m+1), ∑ T ∈ Finset.univ.powersetCard t, f T := by
  simpa using (Finset.sum_powerset (Finset.univ : Finset (Fin m)) f)
theorem sb_cube_witness {m : ℕ} (hm : 1 ≤ m) : ∃ ψ : SBCube m → ℝ, (∑ x, |ψ x|) = 1 ∧ 7/17 ≤ ψ (fun _ => false) ∧ ∀ I : Finset (Fin m), I.card < sbDegree m → sbCoeff ψ I = 0 := by
  classical
  let Z := ∑ t ∈ Finset.range (m+1), |sbRaw m t|
  have ⟨hpZ,hMass⟩ := sb_witness_mass hm
  change 0<Z at hpZ
  let w (t : ℕ) := sbRaw m t / Z / (m.choose t:ℝ)
  let ψ : SBCube m → ℝ := fun x => w ((setCube m).symm x).card
  have hψ (T : Finset (Fin m)) : ψ (setCube m T) = w T.card := by simp [ψ]
  have bySheet (f : SBCube m → ℝ) : ∑ x, f x = ∑ t ∈ Finset.range (m+1), ∑ T ∈ Finset.univ.powersetCard t, f (setCube m T) := (Equiv.sum_comp _ _).symm.trans (sheetSum _)
  refine ⟨ψ, ?_, ?_, ?_⟩
  · rw [bySheet]; simp_rw [hψ]
    have hsheet (t) (ht : t ∈ Finset.range (m+1)) : (∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard t, |w T.card|) = |sbRaw m t| / Z := by
      have hc : (0:ℝ) < (m.choose t:ℝ) := by exact_mod_cast Nat.choose_pos (show t ≤ m by have := Finset.mem_range.mp ht; omega)
      calc _ = ∑ _T ∈ (Finset.univ : Finset (Fin m)).powersetCard t, |w t| := Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_powersetCard.mp hT).2]
           _ = _ := by simp [w, abs_div, abs_of_pos hpZ, abs_of_pos hc]; field_simp
    rw [Finset.sum_congr rfl hsheet, ← Finset.sum_div]; exact div_self hpZ.ne'
  · have he : (setCube m).symm (fun _ => false) = ∅ := by ext; simp [setCube]
    simp [ψ, he, w]; exact (le_div_iff₀ hpZ).2 hMass
  · intro I hI
    suffices h : (∑ x, ψ x * sbChar I x) = 0 by simp [sbCoeff, h]
    have mono (J : Finset (Fin m)) (hJ : J ∈ I.powerset) : (∑ t ∈ Finset.range (m+1), w t * ∑ T ∈ Finset.univ.powersetCard t, (if J ⊆ T then (1:ℝ) else 0)) = 0 := by
      have hdeg : (descPochhammer ℝ J.card).natDegree < sbDegree m := by rw [descPochhammer_natDegree]; exact (Finset.card_le_card (Finset.mem_powerset.mp hJ)).trans_lt hI
      have H := sb_witness_moments hm _ hdeg
      simp only [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at H
      have hj : (J.card.factorial:ℝ) ≠ 0 := by positivity
      have hq : (m.choose J.card:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (show J.card ≤ m by simpa using J.card_le_univ)).ne'
      calc _ = ∑ t ∈ Finset.range (m+1), (sbRaw m t*((J.card.factorial:ℝ)*(t.choose J.card:ℝ)))/(Z*(m.choose J.card:ℝ)*J.card.factorial) := by
                apply Finset.sum_congr rfl; intro t ht
                have hs := sliceRatio (m:=m) (t:=t) (by have := Finset.mem_range.mp ht; omega) J
                dsimp [w]; rw [div_mul_eq_mul_div, mul_div_assoc, hs]; field_simp [hpZ.ne', hj, hq] <;> ring
           _ = _ := by rw [← Finset.sum_div, H]; simp
    rw [bySheet]; simp_rw [hψ, charExpand]
    calc _ = ∑ t ∈ Finset.range (m+1), ∑ J ∈ I.powerset, (-2:ℝ)^J.card * (w t * ∑ T ∈ Finset.univ.powersetCard t, (if J ⊆ T then (1:ℝ) else 0)) := by
               apply Finset.sum_congr rfl; intro t ht
               simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro J hJ
               apply Finset.sum_congr rfl; intro T hT; rw [(Finset.mem_powersetCard.mp hT).2]; ring
         _ = _ := by rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]; apply Finset.sum_eq_zero; intro J hJ; rw [mono J hJ, mul_zero]
