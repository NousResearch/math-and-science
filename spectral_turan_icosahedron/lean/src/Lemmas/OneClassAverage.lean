import Lemmas.GoodMaskEdges
open scoped Classical
theorem icoOneClassAverage {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A B C U X Y : Finset (Fin n)) (dis : Disjoint A U) (good : ∀ x ∈ B \ X, ∀ y ∈ C \ Y, ¬ ∃ p : Fin 6 ↪ Fin n, (∀ i, p i ∈ A ∪ U.filter (fun v => G.Adj v x ∧ G.Adj v y)) ∧ ∀ j : Fin 5, G.Adj (p j.castSucc) (p j.succ)) (hA : ¬ ∃ p : Fin 6 ↪ Fin n, (∀ i, p i ∈ A) ∧ ∀ j : Fin 5, G.Adj (p j.castSucc) (p j.succ)) : (∑ v ∈ A, (A.filter (G.Adj v)).card) * B.card * C.card + 2*(∑ v ∈ U, (A.filter (G.Adj v)).card * (B.filter (G.Adj v)).card * (C.filter (G.Adj v)).card) ≤ 4*(A.card+U.card)*B.card*C.card + 2*U.card*A.card*(X.card*C.card+B.card*Y.card) := by
  let d (v : Fin n) := (A.filter (G.Adj v)).card
  let E := ∑ v ∈ A, d v
  let f (x y v : Fin n) := if G.Adj v x then (if G.Adj v y then d v else 0) else 0
  let L := 2*U.card*A.card
  let M := 4*(A.card+U.card)
  let bad (s : Finset (Fin n)) (x : Fin n) : ℕ := if x ∈ s then 1 else 0
  have he : E ≤ 4*A.card := by
    have hh := icoGoodMaskEdges G A ∅ (by simp) (by simpa using hA)
    simpa [E,d] using hh
  have bd (x y : Fin n) : (∑ v ∈ U, f x y v) ≤ U.card*A.card := by
    have hpt (v : Fin n) (_ : v ∈ U) : f x y v ≤ A.card := by
      dsimp [f]; split_ifs <;> first | exact Finset.card_filter_le .. | omega
    simpa using Finset.sum_le_sum hpt
  have allp (x) (hx : x ∈ B) (y) (hy : y ∈ C) : E + 2*(∑ v ∈ U, f x y v) ≤ M + L*bad X x + L*bad Y y := by
    have triv : E+2*(∑ v ∈ U, f x y v) ≤ M+L := by dsimp [M,L]; nlinarith only [he,bd x y,Nat.zero_le U.card]
    by_cases bx : x ∈ X
    · simp [bad,bx]; omega
    by_cases by' : y ∈ Y
    · simpa [bad,bx,by'] using triv
    have h := good x (Finset.mem_sdiff.mpr ⟨hx,bx⟩) y (Finset.mem_sdiff.mpr ⟨hy,by'⟩)
    let S := U.filter (fun v => G.Adj v x ∧ G.Adj v y)
    have hb := icoGoodMaskEdges G A S (dis.mono_right (Finset.filter_subset _ _)) h
    have su : S.card ≤ U.card := Finset.card_filter_le ..
    have eq : (∑ v ∈ S, d v) = ∑ v ∈ U, f x y v := by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro v hv; simp [f]; split_ifs <;> tauto
    change E+2*(∑ v ∈ S, d v) ≤ _ at hb
    rw [eq] at hb
    simp [bad,bx,by',M]; omega
  have evalU (v : Fin n) : (∑ x ∈ B, ∑ y ∈ C, f x y v) = (d v)*(B.filter (G.Adj v)).card*(C.filter (G.Adj v)).card := by
    simp only [f,Finset.sum_ite_irrel,Finset.sum_const_zero,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
    ac_rfl
  have sumU : (∑ x ∈ B, ∑ y ∈ C, ∑ v ∈ U, f x y v) = ∑ v ∈ U, d v*(B.filter (G.Adj v)).card*(C.filter (G.Adj v)).card := by
    calc
      _ = ∑ x ∈ B, ∑ v ∈ U, ∑ y ∈ C, f x y v := Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ v ∈ U, ∑ x ∈ B, ∑ y ∈ C, f x y v := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun v _ => evalU v
  have badB : (∑ x ∈ B, bad X x) ≤ X.card := by simpa [bad] using (Finset.card_le_card (Finset.inter_subset_right : B ∩ X ⊆ X))
  have badC : (∑ y ∈ C, bad Y y) ≤ Y.card := by simpa [bad] using (Finset.card_le_card (Finset.inter_subset_right : C ∩ Y ⊆ Y))
  have bound := Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => allp x hx y hy
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum] at bound
  rw [sumU] at bound
  change E*B.card*C.card+2*(∑ v ∈ U, d v*_*_) ≤ M*B.card*C.card+L*(X.card*C.card+B.card*Y.card)
  nlinarith only [bound,Nat.mul_le_mul_right (L*C.card) badB,Nat.mul_le_mul_right (L*B.card) badC]
