import Lemmas.FrozenPathJoin

private theorem icoPadSelect {n k t d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q : Fin k → Fin n) (B : Finset (Fin n)) (hb : k*d+t ≤ B.card)
    (h : ∀ i, (B.filter (fun v => ¬G.Adj (q i) v)).card ≤ d) :
    ∃ b : Fin t ↪ Fin n, (∀ j, b j ∈ B) ∧ ∀ i j, G.Adj (q i) (b j) := by
  let bad (i : Fin k) := B.filter (fun v => ¬G.Adj (q i) v)
  let U := Finset.univ.biUnion bad
  have hu : U.card ≤ k*d := by simpa [U] using Finset.card_biUnion_le_card_mul Finset.univ bad d (fun i _ => h i)
  have hs : t ≤ (B \ U).card := by have := Finset.le_card_sdiff U B; omega
  let b := (B \ U).orderEmbOfCardLe hs
  have hmem (j : Fin t) := Finset.mem_sdiff.mp ((B \ U).orderEmbOfCardLe_mem hs j)
  refine ⟨b.toEmbedding, fun j => (hmem j).1, ?_⟩
  intro i j
  by_contra ht
  exact (hmem j).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨(hmem j).1, ht⟩⟩)

theorem icoOrdinaryPathPad {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p : Fin 6 ↪ Fin n) (B C : Finset (Fin n)) (hp : ∀ k : Fin 5, G.Adj (p k.castSucc) (p k.succ)) (hb : 6*d+3 ≤ B.card) (hc : 9*d+3 ≤ C.card) (hpB : ∀ i, (B.filter (fun v => ¬ G.Adj (p i) v)).card ≤ d) (hpC : ∀ i, (C.filter (fun v => ¬ G.Adj (p i) v)).card ≤ d) (hBC : ∀ b ∈ B, (C.filter (fun v => ¬ G.Adj b v)).card ≤ d) : SpectralTuranIcosahedron.ContainsIcosahedron G := by
  obtain ⟨b, hbmem, hpb⟩ := icoPadSelect G p B hb hpB
  have hq : ∀ i, (C.filter (fun v => ¬ G.Adj (Fin.append p b i) v)).card ≤ d := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using hpC j
    · simpa only [Fin.append_right] using hBC (b j) (hbmem j)
  obtain ⟨c, _, hqc⟩ := icoPadSelect G (Fin.append p b) C hc hq
  exact icoFrozenPathJoin G p b c hp hpb (fun i j => by simpa only [Fin.append_left] using hqc (Fin.castAdd 3 i) j) (fun i j => by simpa only [Fin.append_right] using hqc (Fin.natAdd 6 i) j)
