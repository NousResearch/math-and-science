import Lemmas.BenchmarkPartition
import Lemmas.SecularFamily
import Lemmas.SecularRoot
import Lemmas.MultipartiteCompare

private theorem icoPartitionSize {n k : ℕ} (c : Fin n → Fin k) : ∑ i, (icoPart c i).card = n := by
  simpa [icoPart] using Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin n)) Finset.univ c

theorem icoBalanceJoin {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (hj : icoJoin G) : icoRad G ≤ icoRad (SpectralTuranIcosahedron.extremalIcosa n) := by
  obtain ⟨c,hc,hc₁⟩ := hj
  obtain ⟨d,hd,hd₁,q,hdq⟩ := icoBenchmarkPartition hn
  apply icoMultipartiteCompare (by omega) G _ c d hc hd
  · intro t ht
    apply icoSecularFamily (fun i => (icoPart c i).card) (fun i => (icoPart d i).card) ((icoPartitionSize c).trans (icoPartitionSize d).symm) q _ ht
    intro i
    by_cases h : i.val < 2
    · exact Or.inl ((hc₁ i h).trans (hd₁ i h).symm)
    · exact Or.inr (hdq i (by omega))
  · exact icoSecularRoot (fun i => (icoPart d i).card) (hd₁ 0 (by decide)) (hd₁ 1 (by decide))
