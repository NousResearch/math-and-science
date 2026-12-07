import Lemmas.OrdinaryPathPad
open scoped Classical

theorem icoCrossMissEdDeg {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (v : Fin n) (T : Finset (Fin n)) (h : ∀ w ∈ T, c w ≠ c v) : ((T.filter (fun w => ¬G.Adj v w)).card : ℝ) ≤ icoEdDeg G c v := by
  unfold icoEdDeg
  exact_mod_cast Finset.card_le_card (show T.filter (fun w => ¬G.Adj v w) ⊆ Finset.univ.filter (fun w => (c w = c v ∧ G.Adj v w) ∨ (c w ≠ c v ∧ ¬G.Adj v w)) by
    intro w hw
    obtain ⟨hw, hn⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨h w hw, hn⟩⟩)

theorem icoMaskAuxNoPath {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (R S B C : Finset (Fin n)) (a b e : Fin 3) (hab : b ≠ a) (hae : e ≠ a) (hbe : e ≠ b) (D : ℝ) (hf : icoFree G) (hed : ∀ v ∉ R, icoEdDeg G c v ≤ D) (hB : B ⊆ icoPart c b \ R) (hC : C ⊆ icoPart c e \ R) (hSB : ∀ v ∈ S, ∀ w ∈ B, G.Adj v w) (hSC : ∀ v ∈ S, ∀ w ∈ C, G.Adj v w) (hb : 6*⌊D⌋₊+3 ≤ B.card) (hc : 9*⌊D⌋₊+3 ≤ C.card) : ¬ ∃ p : Fin 6 ↪ Fin n, (∀ i, p i ∈ (icoPart c a \ R) ∪ S) ∧ ∀ k : Fin 5, G.Adj (p k.castSucc) (p k.succ) := by
  rintro ⟨p,hp,hpath⟩
  have cmem {v : Fin n} {i : Fin 3} (hv : v ∈ icoPart c i \ R) : c v = i ∧ v ∉ R := by
    simpa [icoPart] using hv
  have miss {v : Fin n} {T : Finset (Fin n)} {i : Fin 3} (hv : v ∉ R) (hT : T ⊆ icoPart c i \ R) (hi : i ≠ c v) : (T.filter (fun w => ¬G.Adj v w)).card ≤ ⌊D⌋₊ := by
    apply Nat.le_floor
    apply (icoCrossMissEdDeg G c v T ?_).trans (hed v hv)
    intro w hw
    simpa only [(cmem (hT hw)).1] using hi
  have covered {v : Fin n} {T : Finset (Fin n)} (h : ∀ w ∈ T, G.Adj v w) : (T.filter (fun w => ¬G.Adj v w)).card ≤ ⌊D⌋₊ := by
    have he : T.filter (fun w => ¬G.Adj v w) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro w hw hn
      exact hn (h w hw)
    simp [he]
  apply hf (icoOrdinaryPathPad G p B C hpath hb hc ?_ ?_ ?_)
  · intro j
    rcases Finset.mem_union.mp (hp j) with hj | hj
    · exact miss (cmem hj).2 hB (by simpa only [(cmem hj).1] using hab)
    · exact covered (hSB _ hj)
  · intro j
    rcases Finset.mem_union.mp (hp j) with hj | hj
    · exact miss (cmem hj).2 hC (by simpa only [(cmem hj).1] using hae)
    · exact covered (hSC _ hj)
  · intro v hv
    exact miss (cmem (hB hv)).2 hC (by simpa only [(cmem (hB hv)).1] using hbe)
