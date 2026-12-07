import Lemmas.ThreeCenterCap
open scoped Classical
private theorem excessChoose (k : ℕ) : k ≤ 2+k.choose 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases h : 2 ≤ k
    · have hp := Nat.choose_pos h
      have hh : (k+1).choose 3 = k.choose 2 + k.choose 3 := Nat.choose_succ_succ k 2
      omega
    · omega

theorem icoCenterAverage {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (S : Finset (Fin n)) (H : ℕ) (cap : ∀ p : Fin 3 ↪ Fin n, (∀ j, p j ∈ S) → ∃ i : Fin 3, ((icoPart c i).filter (fun w => ∀ j, G.Adj (p j) w)).card ≤ H) : let P := icoPart c; (∑ v ∈ S, ((P 0).filter (G.Adj v)).card * ((P 1).filter (G.Adj v)).card * ((P 2).filter (G.Adj v)).card) ≤ 2*((P 0).card*(P 1).card*(P 2).card) + S.card.choose 3 * (H*n^2) := by
  intro P
  let X := (P 0 ×ˢ P 1) ×ˢ P 2
  let center (v : Fin n) (x : (Fin n × Fin n) × Fin n) := (G.Adj v x.1.1 ∧ G.Adj v x.1.2) ∧ G.Adj v x.2
  let NB (T : Finset (Fin n)) (i : Fin 3) := (P i).filter (fun w => ∀ v ∈ T, G.Adj v w)
  have fac (q : Fin n → Prop) : (X.filter (fun x => (q x.1.1 ∧ q x.1.2) ∧ q x.2)).card = ((P 0).filter q).card * ((P 1).filter q).card * ((P 2).filter q).card := by
    rw [← Finset.card_product,← Finset.card_product]; congr 1; ext x; simp [X]; tauto
  let U := S.powersetCard 3
  let good (T : Finset (Fin n)) (x : (Fin n × Fin n) × Fin n) := ∀ v ∈ T, center v x
  have joint (T) : (X.filter (good T)).card = (NB T 0).card * (NB T 1).card * (NB T 2).card := by
    rw [← Finset.card_product,← Finset.card_product]; congr 1; ext x; simp [X,NB,good,center,forall_and]; tauto
  have row (T) (hT : T ∈ U) : (X.filter (good T)).card ≤ H*n^2 := by
    have ht := Finset.mem_powersetCard.mp hT
    have ht3 : 3 ≤ T.card := ht.2.ge
    let p := (T.orderEmbOfCardLe ht3).toEmbedding
    have mem (j) : p j ∈ T := T.orderEmbOfCardLe_mem ht3 j
    obtain ⟨i,hi⟩ := cap p (fun j => ht.1 (mem j))
    have sm : (NB T i).card ≤ H := by
      apply le_trans (Finset.card_le_card ?_) hi
      intro w hw; obtain ⟨hw,ha⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨hw,fun j => ha _ (mem j)⟩
    have bd (j : Fin 3) : (NB T j).card ≤ n := by simpa using (NB T j).card_le_univ
    rw [joint]; fin_cases i
    · change (NB T 0).card ≤ H at sm
      calc
        _ ≤ H*n*n := Nat.mul_le_mul (Nat.mul_le_mul sm (bd 1)) (bd 2)
        _ = _ := by ring
    · change (NB T 1).card ≤ H at sm
      calc
        _ ≤ n*H*n := Nat.mul_le_mul (Nat.mul_le_mul (bd 0) sm) (bd 2)
        _ = _ := by ring
    · change (NB T 2).card ≤ H at sm
      calc
        _ ≤ n*n*H := Nat.mul_le_mul (Nat.mul_le_mul (bd 0) (bd 1)) sm
        _ = _ := by ring
  have point (x) : (S.filter (fun v => center v x)).card ≤ 2+(U.filter (fun T => good T x)).card := by
    let Y := S.filter (fun v => center v x)
    have eq : U.filter (fun T => good T x) = Y.powersetCard 3 := by
      ext T; simp only [U,Y,Finset.mem_filter,Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hs,h3⟩,hg⟩; exact ⟨fun v hv => Finset.mem_filter.mpr ⟨hs hv,hg v hv⟩,h3⟩
      · rintro ⟨hs,h3⟩; exact ⟨⟨fun v hv => (Finset.mem_filter.mp (hs hv)).1,h3⟩,fun v hv => (Finset.mem_filter.mp (hs hv)).2⟩
    rw [eq,Finset.card_powersetCard]; exact excessChoose Y.card
  calc
    _ = ∑ v ∈ S, (X.filter (center v)).card := Finset.sum_congr rfl fun v _ => (fac (G.Adj v)).symm
    _ = ∑ x ∈ X, (S.filter (fun v => center v x)).card := by simp only [Finset.card_filter]; exact Finset.sum_comm
    _ ≤ ∑ x ∈ X, (2+(U.filter (fun T => good T x)).card) := Finset.sum_le_sum fun x _ => point x
    _ = 2*X.card + ∑ T ∈ U, (X.filter (good T)).card := by
      rw [Finset.sum_add_distrib]; congr 1
      · simp [Nat.mul_comm]
      · simp only [Finset.card_filter]; exact Finset.sum_comm
    _ ≤ 2*X.card + ∑ _T ∈ U, H*n^2 := Nat.add_le_add_left (Finset.sum_le_sum row) _
    _ = _ := by simp [U,X]
