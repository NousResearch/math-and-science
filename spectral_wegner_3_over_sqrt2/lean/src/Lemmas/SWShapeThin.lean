import Lemmas.SWCoreExclude
open SpectralWegner3Sqrt2 SimpleGraph
open scoped Classical

def SWShapeThin {n : ℕ} (G : SimpleGraph (Fin n)) : Prop := ∀ (m : ℕ) (H : SimpleGraph (Fin m)) (c : H.Copy G), H.Connected → (∀ i, 2 ≤ H.degree i) → ∀ i, H.degree i=2

theorem swShapeThin {n : ℕ} (G : SimpleGraph (Fin n)) (hs : SpectralRadiusLe G (3/Real.sqrt 2)) : SWShapeThin G := by
  intro m H c conn hd i
  have t := hd i
  by_contra hn
  exact swCoreExclude G H c.toHom c.injective conn hd i (by omega) hs
