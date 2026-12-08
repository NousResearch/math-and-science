import Lemmas.Data
import Lemmas.WedgeSpan
namespace G2So4InstantonObstruction
noncomputable section
open Submodule
abbrev wMatrix {ι : Type} (f : ι → Form 3) : Matrix (IncTuple 3) ι ℝ := fun t j => f j t
private theorem wRank {ι : Type} [Fintype ι] (f : ι → Form 3) : Module.finrank ℝ (span ℝ (Set.range f)) = (wMatrix f).rank := by
  let e := (EuclideanSpace.equiv (IncTuple 3) ℝ).toLinearEquiv
  rw [← e.finrank_map_eq, map_span, ← Set.range_comp, Matrix.rank_eq_finrank_span_cols]
  rfl
abbrev wjoin (i : Fin 8) : (Fin 8 × Fin 6) ⊕ IncTuple 2 → Form 3 := Sum.elim wcol (fun j => wedge1 (stdBasis i) ((EuclideanSpace.basisFun (IncTuple 2) ℝ) j))
theorem wedgeMatrixRanks : Module.finrank ℝ W3 = (wMatrix wcol).rank ∧ ∀ i : Fin 8, Module.finrank ℝ ↥(W3 ⊔ LinearMap.range (wedge1 (k := 2) (stdBasis i))) = (wMatrix (wjoin i)).rank := by
  constructor
  · rw [wedgeFiniteSpan, wRank]
  intro i
  let b := (EuclideanSpace.basisFun (IncTuple 2) ℝ).toBasis
  rw [wedgeFiniteSpan, LinearMap.range_eq_map, ← b.span_eq, map_span, ← Set.range_comp, ← span_union, ← Set.Sum.elim_range, wRank]
  rfl
end
end G2So4InstantonObstruction
