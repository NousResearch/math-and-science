import Lemmas.WindowSpectralZones
open Finset Real
namespace V7
lemma winTupleMultiplicity {k m : ℕ} (S : Finset (Fin k → ℕ)) (h : ∀ v ∈ S, (∏ i, v i) = m ∧ ∀ i, (v i).Prime) : S.card ≤ k.factorial := by
  classical
  by_cases he : S.Nonempty
  · obtain ⟨f,hf⟩ := he
    have hp (v) (hv : v∈S) : (List.ofFn v).Perm m.primeFactorsList := Nat.primeFactorsList_unique (by simpa only [List.prod_ofFn] using (h v hv).1) (fun n hn => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hn; exact (h v hv).2 i)
    calc
      _ ≤ m.primeFactorsList.permutations.toFinset.card := Finset.card_le_card_of_injOn List.ofFn (fun v hv => List.mem_toFinset.mpr (List.mem_permutations.mpr (hp v hv))) List.ofFn_injective.injOn
      _ ≤ _ := List.toFinset_card_le _
      _ = _ := by rw [List.length_permutations,←(hp f hf).length_eq,List.length_ofFn]
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]
lemma winGroupAtoms {k : ℕ} (S : Finset (Fin k → ℕ)) (D : Finset ℕ) (w : (Fin k → ℕ) → ℝ) (W : ℝ) (hW : 0 ≤ W) (h : ∀ v ∈ S, (∏ i, v i) ∈ D ∧ (∀ i, (v i).Prime) ∧ w v ≤ W) : (∑ v ∈ S, w v) ≤ D.card*(k.factorial:ℝ)*W := by
  classical
  let g := fun v : Fin k → ℕ => ∏ i, v i
  rw [←Finset.sum_fiberwise_of_maps_to (g := g) (fun v hv => (h v hv).1) w]
  have H (m : ℕ) (_hm : m∈D) : (∑ v ∈ S.filter (fun v => g v=m), w v) ≤ (k.factorial:ℝ)*W := by
    let F := S.filter (fun v => g v=m)
    have hh := winTupleMultiplicity F (m := m) (fun v hv => ⟨(Finset.mem_filter.mp hv).2,(h v (Finset.mem_filter.mp hv).1).2.1⟩)
    have H := Finset.sum_le_card_nsmul F w W (fun v hv => (h v (Finset.mem_filter.mp hv).1).2.2)
    exact H.trans (by simpa only [nsmul_eq_mul] using mul_le_mul_of_nonneg_right (show (F.card:ℝ)≤k.factorial by exact_mod_cast hh) hW)
  calc
    _ ≤ _ := Finset.sum_le_sum H
    _ = _ := by simp; ring
theorem windowAtomMass {k : ℕ} {Y B L d : ℝ} (hB : 0 ≤ B) (hL : 0 < L) (hd : 0 < d) (S : Finset (Fin k → ℕ)) (D : Finset ℕ) (kern : (Fin k → ℕ) → ℝ) (h : ∀ v ∈ S, (∏ i, v i) ∈ D ∧ L ≤ ((∏ i, v i : ℕ):ℝ) ∧ (∀ i, (v i).Prime ∧ log (v i) ≤ B) ∧ kern v ≤ 1/d) : (∑ v ∈ S, (∏ i, weight Y (v i))*kern v) ≤ (D.card:ℝ)*k.factorial*(B^k/L*(1/d)) := by
  apply winGroupAtoms _ _ _ _ (by positivity)
  intro v hv
  obtain ⟨hD,hM,hp,hker⟩ := h v hv
  have nn (i : Fin k) : 0 ≤ weight Y (v i) := by unfold weight; exact mul_nonneg (div_nonneg (log_nonneg (by exact_mod_cast (hp i).1.one_le)) (by positivity)) (le_max_left _ _)
  have H (i : Fin k) : weight Y (v i) ≤ B/(v i) := by
    unfold weight
    calc
      _ ≤ (log (v i)/(v i))*1 := mul_le_mul_of_nonneg_left (max_le (by norm_num) (by linarith [abs_nonneg (log (v i / Y))])) (div_nonneg (log_nonneg (by exact_mod_cast (hp i).1.one_le)) (by positivity))
      _ ≤ _ := by rw [mul_one]; exact div_le_div_of_nonneg_right (hp i).2 (by positivity)
  have HH : (∏ i, weight Y (v i)) ≤ B^k/L := by
    calc
      _ ≤ ∏ i, B/(v i) := Finset.prod_le_prod₀ (fun i _ => nn i) (fun i _ => H i)
      _ = B^k / ((∏ i, v i : ℕ):ℝ) := by simp [Finset.prod_div_distrib]
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hL hM
  exact ⟨hD,fun i => (hp i).1, (mul_le_mul_of_nonneg_left hker (Finset.prod_nonneg (fun i _ => nn i))).trans (mul_le_mul_of_nonneg_right HH (by positivity))⟩
end V7
