import Mathlib
open scoped Classical
noncomputable section
def icoOrdDS {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S T : Finset (Fin n)) := ∑ x ∈ S, (T.filter (G.Adj x)).card
theorem icoOrdDSSwap {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A B : Finset (Fin n)) : icoOrdDS G A B = icoOrdDS G B A := by
  unfold icoOrdDS; simp_rw [Finset.card_filter]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => if_congr (G.adj_comm w v) rfl rfl
private theorem cut {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C T S : Finset (Fin n)) (ht : T ⊆ C) : icoOrdDS G C S = icoOrdDS G (C\T) S + icoOrdDS G T S := (Finset.sum_sdiff ht).symm
theorem icoOrdDSSplit {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C T : Finset (Fin n)) (ht : T ⊆ C) : icoOrdDS G C C = icoOrdDS G T T + 2*icoOrdDS G (C\T) T + icoOrdDS G (C\T) (C\T) := by
  rw [cut G C T C ht,icoOrdDSSwap G (C\T) C,cut G C T _ ht,icoOrdDSSwap G T C,cut G C T _ ht,icoOrdDSSwap G T (C\T)]; omega
theorem icoOrdDSDelete {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C T : Finset (Fin n)) (ht : T ⊆ C) : icoOrdDS G C C ≤ icoOrdDS G T T + 2*icoOrdDS G (C\T) C := by
  have h := icoOrdDSSplit G C T ht
  have j := cut G C T (C\T) ht
  rw [←icoOrdDSSwap G (C\T) C,icoOrdDSSwap G T (C\T)] at j; omega
theorem icoOrdDSCap {n d} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A B : Finset (Fin n)) (h : ∀ x ∈ A, (B.filter (G.Adj x)).card ≤ d) : icoOrdDS G A B ≤ A.card*d := by simpa [icoOrdDS] using Finset.sum_le_card_nsmul A (fun x => (B.filter (G.Adj x)).card) d h

theorem icoOrdWeightedLeaf {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A S : Finset (Fin n)) (hs : S.Nonempty) (hm : ∀ v ∈ A, (S.filter (fun b => ¬ G.Adj v b)).card ≤ d) : ∃ b ∈ S, let C := A.filter (G.Adj b); (∑ v ∈ A, (A.filter (G.Adj v)).card)*S.card ≤ (∑ v ∈ C, (C.filter (G.Adj v)).card)*S.card + 2*d*(∑ v ∈ A, (A.filter (G.Adj v)).card) := by
  let w (v : Fin n) := (A.filter (G.Adj v)).card
  let loss (b : Fin n) := ∑ v ∈ A, if G.Adj v b then 0 else w v
  have total : (∑ b ∈ S, loss b) ≤ d * icoOrdDS G A A := by
    dsimp only [loss]; rw [Finset.sum_comm]; unfold icoOrdDS; rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro v hv
    have eq (b : Fin n) : (if G.Adj v b then 0 else w v) = (if ¬G.Adj v b then 1 else 0)*w v := by split_ifs <;> simp_all
    simp_rw [eq,← Finset.sum_mul,Finset.sum_boole]; exact Nat.mul_le_mul_right _ (hm v hv)
  obtain ⟨b,hb,hmin⟩ := S.exists_min_image loss hs
  refine ⟨b,hb,?_⟩
  let C := A.filter (G.Adj b)
  have low : S.card*loss b ≤ ∑ t ∈ S, loss t := by simpa using Finset.sum_le_sum (s:=S) (fun t ht => hmin t ht)
  have eq : icoOrdDS G (A\C) A = loss b := by
    have ee : A\C = A.filter (fun v => ¬ G.Adj v b) := by ext v; simp [C,G.adj_comm b v]; tauto
    rw [ee]; unfold icoOrdDS loss; rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro v hv; simp [w]
  have H := icoOrdDSDelete G A C (Finset.filter_subset _ _)
  rw [eq] at H
  change icoOrdDS G A A*S.card ≤ icoOrdDS G C C*S.card+2*d*icoOrdDS G A A
  have H1 := Nat.mul_le_mul_right S.card H
  have H2 := Nat.mul_le_mul_left 2 (low.trans total)
  nlinarith only [H1,H2]
