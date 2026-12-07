import Lemmas.EditAccounting
open scoped Classical

theorem icoTransversalDelete {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (D : ℝ) (hD : 0 < D) (hs : 4 * (icoInt G c Finset.univ + icoHole G c) ≤ D^2) : ∃ R : Finset (Fin n), (R.card : ℝ) ≤ D/2 ∧ ∀ v ∉ R, icoEdDeg G c v ≤ D := by
  let R := Finset.univ.filter (fun v => D < icoEdDeg G c v)
  have total := (icoEditAccounting G c ∅ ∅ (by rfl)).1
  have nn (v : Fin n) : 0 ≤ icoEdDeg G c v := by unfold icoEdDeg; positivity
  have h := (Finset.sum_le_sum (s:=R) (f:=fun _ => D) (g:=icoEdDeg G c) (fun v hv => (Finset.mem_filter.mp hv).2.le)).trans (Finset.sum_le_univ_sum_of_nonneg nn)
  have mass : (R.card:ℝ)*D ≤ ∑ v, icoEdDeg G c v := by simpa using h
  refine ⟨R, (le_of_mul_le_mul_right ?_ hD), ?_⟩
  · nlinarith only [mass,total,hs]
  · intro v hv; exact le_of_not_gt (fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
