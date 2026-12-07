import Lemmas.FrozenFour

open SpectralTuranIcosahedron

theorem icoJoinFree {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 5) (hc : ∀ a b, G.Adj a b → c a ≠ c b) (hh : ∀ i : Fin 5, i.val < 2 → (icoPart c i).card ≤ 1) : icoFree G := by
  classical
  rintro ⟨f, hf, he⟩
  let p := c ∘ f
  have small (i : Fin 5) (hi : i.val < 2) : (icoPart p i).card ≤ 1 := by
    apply le_trans (Finset.card_le_card_of_injOn f (t := icoPart c i) ?_ hf.injOn) (hh i hi)
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
  have cap (i : Fin 5) : (icoPart p i).card ≤ 3 := by
    by_contra! h
    obtain ⟨s, hs, h4⟩ := Finset.exists_subset_card_eq (show 4 ≤ (icoPart p i).card by omega)
    let e := s.orderEmbOfFin h4
    have col (j : Fin 4) : c (f (e j)) = i := (Finset.mem_filter.mp (hs (s.orderEmbOfFin_mem h4 j))).2
    have noEdge (a b : Fin 4) (hlt : a < b) (h : icosaAdj (e a) (e b) = true) : False :=
      hc _ _ (he _ _ ⟨(e.strictMono hlt).ne, h⟩) ((col a).trans (col b).symm)
    rcases icoFrozenFour (e 0) (e 1) (e 2) (e 3) (e.strictMono (by decide)) (e.strictMono (by decide)) (e.strictMono (by decide)) with h | h | h | h | h | h
    · exact noEdge 0 1 (by decide) h
    · exact noEdge 0 2 (by decide) h
    · exact noEdge 0 3 (by decide) h
    · exact noEdge 1 2 (by decide) h
    · exact noEdge 1 3 (by decide) h
    · exact noEdge 2 3 (by decide) h
  have total : 12 = ∑ i : Fin 5, (icoPart p i).card := by
    simpa [icoPart] using Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ) (f := p) (fun _ _ => Finset.mem_univ _)
  rw [Fin.sum_univ_five] at total
  have h0 := small 0 (by decide)
  have h1 := small 1 (by decide)
  have h2 := cap 2
  have h3 := cap 3
  have h4 := cap 4
  omega
