import Lemmas.SWBase
open SimpleGraph SpectralWegner3Sqrt2
open scoped Fin.NatCast

private theorem cycle_forward (n : ℕ) (u : Fin (n+2)) (d : ℕ) :
    (cycleGraph (n+2)).dist u (u + (d : Fin (n+2))) ≤ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.cast_succ, ← add_assoc]
    have he : (cycleGraph (n+2)).Adj (u + (d : Fin (n+2))) (u + (d : Fin (n+2)) + 1) := by
      apply cycleGraph_adj.mpr
      right
      abel
    have ht := (connected_cycleGraph_add_one (n := n+1)).dist_triangle (u := u) (v := u+(d : Fin (n+2))) (w := u+(d : Fin (n+2))+1)
    rw [dist_eq_one_iff_adj.mpr he] at ht
    exact ht.trans (Nat.add_le_add_right ih 1)

private theorem cycle_short (n k : ℕ) (hn : n+2 ≤ 2*k+1) (u v : Fin (n+2)) (hne : u ≠ v) :
    (cycleGraph (n+2)).dist u v ≤ k := by
  have hf (a b : Fin (n+2)) : (cycleGraph (n+2)).dist a b ≤ (b-a).val := by
    simpa [Fin.cast_val_eq_self] using cycle_forward n a (b-a).val
  by_cases h : (v-u).val ≤ k
  · exact (hf u v).trans h
  · rw [dist_comm]
    apply (hf v u).trans
    have hneg : u-v = -(v-u) := by abel
    rw [hneg, Fin.val_neg, ite_eq_right (sub_ne_zero.mpr hne.symm)]
    omega

private theorem cycle_rayleigh (n : ℕ) (r : ℝ) (hr : 2 ≤ r) : SpectralRadiusLe (cycleGraph (n+2)) r := by
  classical
  intro x
  let G := cycleGraph (n+2)
  let A (u v : Fin (n+2)) : ℝ := if G.Adj u v then x u ^ 2 else 0
  have hrow (u : Fin (n+2)) : (∑ v, A u v) ≤ 2*x u^2 := by
    change (∑ v, if G.Adj u v then x u ^ 2 else 0) ≤ _
    rw [← Finset.sum_filter, ← G.neighborFinset_eq_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    change ((cycleGraph (n+2)).neighborFinset u).card.cast ≤ (2 : ℝ)
    exact_mod_cast (show ((cycleGraph (n+2)).neighborFinset u).card ≤ 2 by
      rw [cycleGraph_neighborFinset]
      simpa using Finset.card_insert_le (u-1) ({u+1} : Finset _))
  have hs : (∑ u, ∑ v, A u v) ≤ 2*∑ u, x u^2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun u _ => hrow u
  have htrans : (∑ u, ∑ v, A v u) = ∑ u, ∑ v, A u v := Finset.sum_comm
  have hp (u v : Fin (n+2)) : 2*(if G.Adj u v then x u*x v else 0) ≤ A u v + A v u := by
    by_cases h : G.Adj u v
    · simp [A,h,h.symm]; nlinarith [sq_nonneg (x u-x v)]
    · have h' : ¬ G.Adj v u := fun hv => h hv.symm
      simp [A,h,h']
  have ht := Finset.sum_le_sum (s := Finset.univ) fun u _ => Finset.sum_le_sum (s := Finset.univ) fun v _ => hp u v
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at ht
  rw [htrans] at ht
  have hnorm : 0 ≤ ∑ u, x u^2 := Finset.sum_nonneg fun u _ => sq_nonneg _
  calc
    _ = ∑ u, ∑ v, if G.Adj u v then x u*x v else 0 := by
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _
      by_cases h : (cycleGraph (n+2)).Adj u v <;> simp [G,h]
    _ ≤ 2*∑ u, x u^2 := by linarith
    _ ≤ r*∑ u, x u^2 := mul_le_mul_of_nonneg_right hr hnorm

theorem swPlainCycle (k : ℕ) (hk : 1 ≤ k) (r : ℝ) (hr : 2 ≤ r) : swAdmits k r (2*k+1) := by
  cases k with
  | zero => omega
  | succ j =>
    have hsize : 2*(j+1)+1 = (2*j+1)+2 := by omega
    rw [hsize]
    refine ⟨_, cycleGraph ((2*j+1)+2), Finset.univ, cycle_rayleigh _ r hr, ?_, by simp⟩
    intro u _ v _ hne
    exact ⟨hne, connected_cycleGraph_add_one.preconnected u v, cycle_short _ _ (by omega) u v hne⟩
