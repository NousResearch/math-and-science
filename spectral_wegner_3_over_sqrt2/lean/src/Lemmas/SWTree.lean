import Lemmas.SWTreeOrder
import Lemmas.SWGreedy
open SpectralWegner3Sqrt2
theorem swTree {n k : ℕ} (G : SimpleGraph (Fin n)) (ht : G.IsTree) (r : ℝ) (hs : SpectralRadiusLe G r) : swWin G k r := by
  classical
  obtain ⟨d,hd⟩ := swTreeOrder (k:=k) G ht
  let s := (Finset.univ : Finset (Finset (Fin n))).filter (IsCliqueIn (graphPower G k))
  have he : (∅ : Finset (Fin n)) ∈ s := by simp [s, IsCliqueIn]
  obtain ⟨C,hC,hmax⟩ := s.exists_max_image Finset.card ⟨∅,he⟩
  refine ⟨n,G,C,hs,(Finset.mem_filter.mp hC).2,swGreedy (graphPower G k) ∅ d ?_ hd ?_⟩
  · exact ⟨fun v => False.elim (Finset.notMem_empty _ v.property), fun u => False.elim (Finset.notMem_empty _ u.property)⟩
  · exact fun D hD => hmax D (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hD⟩)
