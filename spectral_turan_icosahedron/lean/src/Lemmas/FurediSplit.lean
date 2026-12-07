import Lemmas.CoarseScores
open scoped Classical
theorem icoFurediSplit {n r : ℕ} (hr : 0 < r) (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (hx : ∀ v, 0 ≤ x v) (S : Finset (Fin n)) (v : Fin n) (c : Fin n → Fin r) (E B : ℝ) (hM : icoMass x S ≤ 1) (hA : let A := S.filter (G.Adj v); icoEdgeMass G x A + icoMonoMass G x c A ≤ (1-1/(r:ℝ))*(icoMass x A)^2 + E) (hd : (∑ w ∈ S, x w * max 0 (icoMass x (S.filter (G.Adj w)) - icoMass x (S.filter (G.Adj v)))) ≤ B) : ∃ d : Fin n → Fin (r+1), icoEdgeMass G x S + icoMonoMass G x d S ≤ (1-1/((r:ℝ)+1))*(icoMass x S)^2 + E + 2*B := by
  let A := S.filter (G.Adj v)
  let d (i : Fin n) : Fin (r+1) := if G.Adj v i then (c i).succ else 0
  let f (i j : Fin n) : ℝ := if ¬G.Adj v i ∧ G.Adj i j then x i*x j else 0
  have sw : (∑ i ∈ S, ∑ j ∈ S, f i j) = ∑ i ∈ S, ∑ j ∈ S, f j i := Finset.sum_comm
  have eq : icoEdgeMass G x S + icoMonoMass G x d S = icoEdgeMass G x A + icoMonoMass G x c A + (∑ i ∈ S, ∑ j ∈ S, f i j) + (∑ i ∈ S, ∑ j ∈ S, f j i) := by
    simp only [icoEdgeMass,icoMonoMass,A,Finset.sum_filter, ← Finset.sum_add_distrib, Finset.ite_sum_zero]
    apply Finset.sum_congr rfl; intro i hi; apply Finset.sum_congr rfl; intro j hj
    by_cases vi : G.Adj v i <;> by_cases vj : G.Adj v j <;> by_cases ij : G.Adj i j <;> by_cases cc : c i = c j <;> simp [d,f,vi,vj,G.adj_comm j i,ij,cc,mul_comm,(Fin.succ_ne_zero (c j)).symm]
  have out : (∑ i ∈ S, ∑ j ∈ S, f i j) ≤ (icoMass x S - icoMass x A)*icoMass x A + B := by
    have sub : (icoMass x S - icoMass x A)*icoMass x A = ∑ i ∈ S, if G.Adj v i then 0 else x i*icoMass x A := by
      simp only [icoMass,A,Finset.sum_filter,← Finset.sum_sub_distrib,Finset.sum_mul]; apply Finset.sum_congr rfl; intro i hi; split_ifs <;> simp
    rw [sub]; apply le_trans _ (add_le_add (le_refl _) hd)
    rw [← Finset.sum_add_distrib]; apply Finset.sum_le_sum; intro i hi
    by_cases vi : G.Adj v i
    · simp [f,vi]; exact mul_nonneg (hx _) (le_max_left _ _)
    · simp only [f,vi,not_false_eq_true,true_and,ite_false]; rw [show (∑ j ∈ S, if G.Adj i j then x i*x j else 0) = x i*icoMass x (S.filter (G.Adj i)) by simp [icoMass,Finset.sum_filter,Finset.mul_sum,mul_ite]]
      change _ ≤ x i*icoMass x A+x i*max 0 (icoMass x (S.filter (G.Adj i))-icoMass x A); rw [← mul_add]; apply mul_le_mul_of_nonneg_left _ (hx i); linarith [le_max_right 0 (icoMass x (S.filter (G.Adj i))-icoMass x A)]
  refine ⟨d, ?_⟩; rw [eq,← sw]; dsimp only at hA; change icoEdgeMass G x A + icoMonoMass G x c A ≤ _ at hA
  have rr : 0 < (r:ℝ) := by exact_mod_cast hr
  have oo : 0 < (r:ℝ)+1 := by linarith
  have quad : (1-1/(r:ℝ))*(icoMass x A)^2 + 2*(icoMass x S-icoMass x A)*icoMass x A ≤ (1-1/((r:ℝ)+1))*(icoMass x S)^2 := by
    field_simp [rr.ne',oo.ne',rr,oo]; nlinarith [sq_nonneg ((r:ℝ)*icoMass x S-((r:ℝ)+1)*icoMass x A)]
  linarith
