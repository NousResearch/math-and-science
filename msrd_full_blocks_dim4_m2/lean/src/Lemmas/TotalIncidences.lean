import Lemmas.MarkedProjection
import Lemmas.HolePencils
import Lemmas.CountContradiction

theorem srLarge (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (hd : Module.finrank F K = 2) (hq : 8 ≤ Fintype.card F) (U : Fin (Fintype.card F) → Submodule F (Fin 4 → K)) (h : SRWeights F K U) : False := by
  classical
  obtain ⟨A, B, hg, hc⟩ := srProjections F K hd (by omega) U h
  have hu := srColumns A B hc
  rw [Fintype.card_units, Nat.sub_sub] at hu
  apply srCountContradiction hq hu
  have hl := fun p => srPlaneLoad F K hd (by omega) (A p) (B p) (hg p)
  split <;> rename_i hp
  · simp only [hp, ↓reduceIte] at hl
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun p _ => hl p)
    simpa [← Finset.mul_sum] using hh
  · simp only [hp, ↓reduceIte] at hl
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun p _ => hl p)
    simpa [← Finset.mul_sum, Nat.mul_assoc] using hh
