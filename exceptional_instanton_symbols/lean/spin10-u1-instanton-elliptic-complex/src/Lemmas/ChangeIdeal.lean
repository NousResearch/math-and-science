import Lemmas.TupleAlternating
import Lemmas.RealComplexParts
namespace Spin10InstantonComplex
noncomputable section
theorem covPull_inv (g : CV ≃ₗ[ℂ] CV) (z : CV) : covPull g (covPull g.symm z) = z := by
  funext i; change evalCov (covPull g.symm z) (g (axis i)) = _; rw [evalCov_pull]; simp [evalCov_axis]
theorem tuplePull_step (g : CV ≃ₗ[ℂ] CV) (k : ℕ) (U : Submodule ℂ (CF k)) : (Submodule.span ℂ {w | ∃ (z : CV) (v : CF k), v ∈ U ∧ w = cwedge k z v}).map (tuplePull g (k+1)).toLinearMap = Submodule.span ℂ {w | ∃ (z : CV) (v : CF k), v ∈ U.map (tuplePull g k).toLinearMap ∧ w = cwedge k z v} := by
  rw [Submodule.map_span]; congr 1; ext w; constructor
  · rintro ⟨_,⟨z,v,hv,rfl⟩,rfl⟩; exact ⟨_,_,⟨v,hv,rfl⟩,tuplePull_cwedge g k z v⟩
  · rintro ⟨z,_,⟨v,hv,rfl⟩,rfl⟩; refine ⟨cwedge k (covPull g.symm z) v,⟨_,_,hv,rfl⟩,?_⟩
    exact (tuplePull_cwedge _ _ _ _).trans (by rw [covPull_inv]; rfl)
theorem tuplePull_range (g : CV ≃ₗ[ℂ] CV) (k : ℕ) (z : CV) : (cwedge k z).range.map (tuplePull g (k+1)).toLinearMap = (cwedge k (covPull g z)).range := by
  ext w; constructor
  · rintro ⟨_,⟨u,rfl⟩,rfl⟩; exact ⟨_,(tuplePull_cwedge g k z u).symm⟩
  · rintro ⟨u,rfl⟩; obtain ⟨v,rfl⟩ := (tuplePull g k).surjective u
    exact ⟨_,⟨v,rfl⟩,tuplePull_cwedge g k z v⟩
end
end Spin10InstantonComplex
