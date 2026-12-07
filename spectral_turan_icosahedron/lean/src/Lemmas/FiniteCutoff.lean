import Mathlib
open scoped Classical
theorem icoFiniteCutoff (C ε : ℝ) (hε : 0 < ε) (δ : ℕ → ℝ) (hδ : ∀ k, 0 < δ k) : ∃ M : ℕ, ∀ n : ℕ, ∀ w : Fin n → ℝ, (∀ v, 0 ≤ w v) → (∑ v, w v) ≤ C → ∃ k ≤ M, ∃ U R : Finset (Fin n), U ⊆ R ∧ U.card ≤ k ∧ R.card ≤ M ∧ (∀ v ∉ R, w v ≤ δ k) ∧ (∑ v ∈ R \ U, w v) ≤ ε := by
  classical
  obtain ⟨J,hJ⟩ := exists_nat_gt (C/ε)
  have big : C < J*ε := (div_lt_iff₀ hε).mp hJ
  let k : ℕ → ℕ := Nat.rec 0 (fun _ m => m + ⌈C/(δ m)⌉₊)
  have mon : Monotone k := monotone_nat_of_le_succ (fun i => by change k i ≤ k i + _; omega)
  refine ⟨k J, ?_⟩
  intro n w hw hC
  let V (i : ℕ) := Finset.univ.filter (fun v => δ (k i) < w v)
  have cardV (i : ℕ) : (V i).card ≤ ⌈C / δ (k i)⌉₊ := by
    have bound := (Finset.sum_le_sum (s:=V i) (f:=fun _ => δ (k i)) (g:=w) (fun v hv => (Finset.mem_filter.mp hv).2.le)).trans ((Finset.sum_le_univ_sum_of_nonneg hw).trans hC)
    have rr : ((V i).card : ℝ)*δ (k i) ≤ C := by simpa using bound
    exact_mod_cast ((le_div_iff₀ (hδ _)).mpr rr).trans (Nat.le_ceil _)
  let U : ℕ → Finset (Fin n) := Nat.rec ∅ (fun i s => s ∪ V i)
  have nested (i : ℕ) : U i ⊆ U (i+1) := Finset.subset_union_left
  have cards (i : ℕ) : (U i).card ≤ k i := by
    induction i with
    | zero => simp [U,k]
    | succ i ih => exact (Finset.card_union_le ..).trans (Nat.add_le_add ih (cardV i))
  have small : ∃ i < J, (∑ v ∈ U (i+1) \ U i, w v) ≤ ε := by
    by_contra! h
    have grow (i : ℕ) (hi : i ≤ J) : (i:ℝ)*ε ≤ ∑ v ∈ U i, w v := by
      induction i with
      | zero => simp [U]
      | succ i ih =>
        have old := ih (by omega)
        have step := h i (by omega)
        have eq := Finset.sum_sdiff (f:=w) (nested i)
        push_cast
        linarith
    linarith [(grow J le_rfl).trans ((Finset.sum_le_univ_sum_of_nonneg hw).trans hC)]
  obtain ⟨i,hi,hs⟩ := small
  refine ⟨k i,mon hi.le,U i,U (i+1),nested i,cards i,(cards _).trans (mon hi),?_,hs⟩
  intro v hv
  by_contra! h
  exact hv (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
