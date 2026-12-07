import Lemmas.MaskAuxNoPath
open scoped Classical
open SpectralTuranIcosahedron
private def altern : Fin 6 → Fin 3 ⊕ Fin 3 := ![.inl 0,.inr 0,.inl 1,.inr 1,.inl 2,.inr 2]
private theorem alternatingPath {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin 3 ↪ Fin n) (h : ∀ i j, G.Adj (a i) (b j)) : ∃ p : Fin 6 ↪ Fin n, (∀ i, (∃ j, p i = a j) ∨ ∃ j, p i = b j) ∧ ∀ k : Fin 5, G.Adj (p k.castSucc) (p k.succ) := by
  let f : Fin 3 ⊕ Fin 3 → Fin n := Sum.elim a b
  have hi : Function.Injective f := by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (a.injective e)
    · exact (G.ne_of_adj (h i j) e).elim
    · exact (G.ne_of_adj (h j i) e.symm).elim
    · exact congrArg Sum.inr (b.injective e)
  have ha : Function.Injective altern := by change ∀ x y, altern x = altern y → x = y; decide
  refine ⟨⟨f ∘ altern,hi.comp ha⟩, ?_, ?_⟩
  · intro i; change (∃ j, f (altern i) = a j) ∨ ∃ j, f (altern i) = b j
    cases altern i with
    | inl j => exact Or.inl ⟨j,rfl⟩
    | inr j => exact Or.inr ⟨j,rfl⟩
  · intro k; fin_cases k <;> first | apply h | apply SimpleGraph.Adj.symm; apply h

theorem icoThreeCenterCap {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (R : Finset (Fin n)) (D : ℝ) (hf : icoFree G) (hed : ∀ v ∉ R, icoEdDeg G c v ≤ D) (p : Fin 3 ↪ Fin n) : ∃ i : Fin 3, ((icoPart c i).filter (fun w => ∀ j, G.Adj (p j) w)).card ≤ R.card + (9*⌊D⌋₊+2) := by
  let A (i : Fin 3) := (icoPart c i).filter (fun w => ∀ j, G.Adj (p j) w)
  let B (i : Fin 3) := A i \ R
  let S := Finset.univ.image p
  by_contra! h
  have big (i : Fin 3) : 9*⌊D⌋₊+3 ≤ (B i).card := by
    have H : R.card + (9*⌊D⌋₊+2) < (A i).card := h i
    have h' : (A i).card ≤ (B i).card + R.card := Finset.card_le_card_sdiff_add_card
    omega
  have sub (i : Fin 3) : B i ⊆ icoPart c i \ R := Finset.sdiff_subset_sdiff_left R (Finset.filter_subset _ _)
  have see (i : Fin 3) (v) (hv : v ∈ S) (w) (hw : w ∈ B i) : G.Adj v w := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2 j
  have h3 : 3 ≤ (B 0).card := by have := big 0; omega
  let b := ((B 0).orderEmbOfCardLe h3).toEmbedding
  have hb (j) : b j ∈ B 0 := (B 0).orderEmbOfCardLe_mem h3 j
  have hp (j) : p j ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ j)
  obtain ⟨q,hq,hpath⟩ := alternatingPath G p b (fun i j => see 0 _ (hp i) _ (hb j))
  apply icoMaskAuxNoPath G c R S (B 1) (B 2) 0 1 2 (by decide) (by decide) (by decide) D hf hed (sub _) (sub _) (see 1) (see 2) (by have := big 1; omega) (big 2)
  refine ⟨q,?_,hpath⟩
  intro j; rcases hq j with ⟨z,hz⟩ | ⟨z,hz⟩
  · exact Finset.mem_union_right _ (hz ▸ hp z)
  · exact Finset.mem_union_left _ (hz ▸ sub 0 (hb z))
