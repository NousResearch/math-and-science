import Lemmas.SWCoreExclude
open SpectralWegner3Sqrt2 SimpleGraph
open scoped Classical

theorem swShapeChordless {n L : ℕ} (G : SimpleGraph (Fin n)) (hL : 3 ≤ L) (c : (cycleGraph L).Copy G) (hs : SpectralRadiusLe G (3 / Real.sqrt 2)) : ∀ i j, G.Adj (c i) (c j) ↔ (cycleGraph L).Adj i j := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hL
  rw [Nat.add_comm] at hk
  subst L
  let C := cycleGraph (k + 3)
  let H := G.comap c
  have sub : C ≤ H := fun _ _ he => c.toHom.map_rel' he
  have conn : H.Connected := Connected.mono sub cycleGraph_connected
  have deg (i) : C.degree i = 2 := cycleGraph_degree_three_le
  have minD (i) : 2 ≤ H.degree i := (deg i).symm.le.trans (degree_le_of_le sub)
  intro i j
  refine ⟨fun h => ?_, fun h => c.toHom.map_rel' h⟩
  by_contra hn
  have d : 3 ≤ H.degree i := by
    have Hlt : C.neighborFinset i ⊂ H.neighborFinset i := by
      apply lt_of_le_of_ne
      · intro a ha; exact (H.mem_neighborFinset i a).mpr (sub ((C.mem_neighborFinset i a).mp ha))
      · intro eq
        apply hn
        apply (C.mem_neighborFinset i j).mp
        rw [eq]; exact (H.mem_neighborFinset i j).mpr h
    have hh := Finset.card_lt_card Hlt
    rw [C.card_neighborFinset_eq_degree,H.card_neighborFinset_eq_degree,deg] at hh
    omega
  exact swCoreExclude G H (Hom.comap c G) c.injective conn minD i d hs
