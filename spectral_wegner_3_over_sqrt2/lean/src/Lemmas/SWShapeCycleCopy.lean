import Lemmas.SWBase
open SimpleGraph
open scoped Classical

theorem swShapeCycleCopy {n : ℕ} (G : SimpleGraph (Fin n)) (ha : ¬ G.IsAcyclic) : ∃ L : ℕ, 3 ≤ L ∧ cycleGraph L ⊑ G := by
  classical
  by_contra h
  apply ha
  intro v p hp
  have hL := hp.isCircuit.three_le_length
  exact h ⟨p.length,hL,(cycleGraph_isContained_iff hL).mpr ⟨v,p,hp,rfl⟩⟩
