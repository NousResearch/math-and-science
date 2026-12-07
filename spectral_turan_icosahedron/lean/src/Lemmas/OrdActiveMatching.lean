import Lemmas.OrdHeadObstruction
import Lemmas.OrdCoreDichotomy
import Lemmas.SingleBudget
open scoped Classical
noncomputable section
theorem icoOrdClassSparse {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (R : Finset (Fin n)) (D : ℝ) (hf : icoFree G) (hed : ∀ v ∉ R, icoEdDeg G c v ≤ D) (hbig : ∀ i, 12*(⌊D⌋₊+1) < (icoPart c i \ R).card) (a b e : Fin 3) (hab : b ≠ a) (hae : e ≠ a) (hbe : e ≠ b) (X : Finset (Fin n)) (hx : X ⊆ icoPart c a \ R) : icoOrdDS G X X ≤ 4*X.card := by
  let P (i : Fin 3) := icoPart c i \ R
  have HB := hbig b; have HC := hbig e
  have np := icoMaskAuxNoPath G c R ∅ (P b) (P e) a b e hab hae hbe D hf hed (by rfl) (by rfl) (by simp) (by simp) (by dsimp [P]; omega) (by dsimp [P]; omega)
  simp only [Finset.union_empty] at np
  have npx : ¬∃ p : Fin 6 ↪ Fin n, (∀ i, p i ∈ X ∪ ∅) ∧ ∀ j : Fin 5, G.Adj (p j.castSucc) (p j.succ) := by
    simp only [Finset.union_empty]; rintro ⟨p,hp,hj⟩; exact np ⟨p,fun i => hx (hp i),hj⟩
  simpa [icoOrdDS] using icoGoodMaskEdges G X ∅ (by simp) npx
theorem icoOrdActiveMatching {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (R : Finset (Fin n)) (D : ℝ) (hf : icoFree G) (hed : ∀ v ∉ R, icoEdDeg G c v ≤ D) (hbig : ∀ i, 12*(⌊D⌋₊+1) < (icoPart c i \ R).card) : let A := icoPart c 0 \ R; let B := icoPart c 1 \ R; ∃ T ⊆ A, (∀ v ∈ T, (T.filter (G.Adj v)).card ≤ 1) ∧ icoOrdDS G A A * icoOrdDS G B B ≤ (icoOrdDS G T T + 10*⌊D⌋₊) * icoOrdDS G B B + 8*⌊D⌋₊*icoOrdDS G A A := by
  intro A B
  let S := B.filter (fun b => (B.filter (G.Adj b)).Nonempty)
  have subB : S ⊆ B := Finset.filter_subset _ _
  have support : icoOrdDS G B B = icoOrdDS G S S := by
    have subeq : ∀ v ∈ B, B.filter (G.Adj v) = S.filter (G.Adj v) := by
      intro v hv; ext w; simp only [S,Finset.mem_filter]; constructor
      · rintro ⟨hw,ha⟩; exact ⟨⟨hw,⟨v,Finset.mem_filter.mpr ⟨hv,ha.symm⟩⟩⟩,ha⟩
      · tauto
    unfold icoOrdDS; rw [← Finset.sum_subset (f:=fun v => (B.filter (G.Adj v)).card) subB (by intro w hw hnot; have hm : ¬ (B.filter (G.Adj w)).Nonempty := fun h => hnot (Finset.mem_filter.mpr ⟨hw,h⟩); simp [Finset.not_nonempty_iff_eq_empty.mp hm])]
    exact Finset.sum_congr rfl fun v hv => congrArg Finset.card (subeq v (subB hv))
  have bs : icoOrdDS G B B ≤ 4*S.card := support ▸ icoOrdClassSparse G c R D hf hed hbig 1 0 2 (by decide) (by decide) (by decide) S subB
  rcases S.eq_empty_or_nonempty with emp|hs
  · rw [emp] at bs; simp only [Finset.card_empty,mul_zero,Nat.le_zero] at bs
    exact ⟨∅,Finset.empty_subset _,by simp,by simp [bs]⟩
  have cmem {v : Fin n} {i : Fin 3} (h : v ∈ icoPart c i \ R) : c v = i ∧ v ∉ R := by simpa [icoPart] using h
  have miss {v : Fin n} {i j : Fin 3} {X : Finset (Fin n)} (hv : v ∈ icoPart c j \ R) (hx : X ⊆ icoPart c i \ R) (hij : i ≠ j) : (X.filter (fun w => ¬G.Adj v w)).card ≤ ⌊D⌋₊ := by
    apply Nat.le_floor; apply (icoCrossMissEdDeg G c v X ?_).trans (hed v (cmem hv).2)
    intro w hw; simpa only [(cmem (hx hw)).1,(cmem hv).1] using hij
  obtain ⟨b,hb,hweight⟩ := icoOrdWeightedLeaf G A S hs (fun v hv => miss hv subB (by decide))
  obtain ⟨t,ht⟩ := (Finset.mem_filter.mp hb).2
  obtain ⟨ht,hbt⟩ := Finset.mem_filter.mp ht
  let C := A.filter (G.Adj b)
  let L := C.filter (G.Adj t)
  have ca : C ⊆ A := Finset.filter_subset _ _
  have lc : L ⊆ C := Finset.filter_subset _ _
  have hX : (C \ L).card ≤ ⌊D⌋₊ := by
    apply le_trans (Finset.card_le_card (t:=(C.filter (fun w => ¬G.Adj t w))) ?_) (miss ht ca (by decide))
    intro v hv; simp [L] at hv ⊢; tauto
  have de (v) (hv : v ∈ C) : (C.filter (G.Adj v)).card ≤ ⌊D⌋₊ := by
    apply Nat.le_floor; apply le_trans _ (hed v (cmem (ca hv)).2); unfold icoEdDeg
    exact_mod_cast Finset.card_le_card (show C.filter (G.Adj v) ⊆ Finset.univ.filter (fun w => (c w = c v ∧ G.Adj v w) ∨ (c w ≠ c v ∧ ¬G.Adj v w)) by intro w hw; obtain ⟨hw,he⟩ := Finset.mem_filter.mp hw; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl ⟨(cmem (ca hw)).1.trans (cmem (ca hv)).1.symm,he⟩⟩)
  have core := icoOrdCoreDichotomy G C L lc hX de (fun X hX => icoOrdClassSparse G c R D hf hed hbig 0 1 2 (by decide) (by decide) (by decide) X (hX.trans ca))
  obtain ⟨T,hT,hdegree,hcost⟩ := core (by
    intro l hl h hh r hr u hu v hv hn hlh hrh huv
    have setC : ∀ z ∈ ({l,h,r,u,v} : Finset _), z ∈ C := by intro z hz; simp at hz; rcases hz with rfl|rfl|rfl|rfl|rfl <;> first | assumption | apply lc; assumption
    have setL : ∀ z ∈ ({l,r,u} : Finset _), z ∈ L := by intro z hz; simp at hz; rcases hz with rfl|rfl|rfl <;> assumption
    exact icoOrdHeadObstruction G c R D hf hed hbig l h r u v b t (fun z hz => ca (setC z hz)) (by intro z hz; simp at hz; rcases hz with rfl|rfl; exact subB hb; exact ht) hn hlh hrh huv hbt (fun z hz => (Finset.mem_filter.mp (setC z hz)).2) (fun z hz => (Finset.mem_filter.mp (setL z hz)).2))
  refine ⟨T,hT.trans ca,hdegree,?_⟩
  change icoOrdDS G A A*S.card ≤ icoOrdDS G C C*S.card + 2*⌊D⌋₊*icoOrdDS G A A at hweight
  change icoOrdDS G C C ≤ icoOrdDS G T T+10*⌊D⌋₊ at hcost
  let m := icoOrdDS G T T+10*⌊D⌋₊
  by_cases hh : icoOrdDS G A A ≤ m
  · exact (Nat.mul_le_mul_right _ hh).trans (Nat.le_add_right ..)
  have eq : icoOrdDS G A A = (icoOrdDS G A A-m)+m := by omega
  have H := Nat.mul_le_mul_left (icoOrdDS G A A-m) bs
  have J := Nat.mul_le_mul_right S.card hcost
  change icoOrdDS G C C*S.card ≤ m*S.card at J
  change icoOrdDS G A A*_ ≤ m*_ + _
  nlinarith only [H,hweight,J,congrArg (fun x => x*icoOrdDS G B B) eq,congrArg (fun x => x*S.card) eq]
