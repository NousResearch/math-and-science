import Lemmas.RealComplexParts
import Lemmas.FiniteSplitColumns
namespace Spin10InstantonComplex
noncomputable section
theorem extendReal_wedgeSpan {k : ℕ} (I : Submodule ℝ (Form k)) : extendReal (Submodule.span ℝ {w | ∃ (x : V) (u : Form k), u ∈ I ∧ w = wedge1 x u}) = Submodule.span ℂ {w | ∃ (z : CV) (v : CF k), v ∈ extendReal I ∧ w = cwedge k z v} := by
  let U := Submodule.span ℝ {w | ∃ (x : V) (u : Form k), u ∈ I ∧ w = wedge1 x u}
  let W := Submodule.span ℂ {w | ∃ (z : CV) (v : CF k), v ∈ extendReal I ∧ w = cwedge k z v}
  change extendReal U = W
  let R : Form (k+1) →ₗ[ℝ] CF (k+1) := { toFun := fun u t => (u t : ℂ), map_add' := by intro a b; ext t; simp, map_smul' := by intro r a; funext t; simp [Complex.real_smul] }
  have he (u : Form (k+1)) : R u = liftPair u 0 := rfl
  have hre : U ≤ (W.restrictScalars ℝ).comap R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,u,hu,rfl⟩
    change R (wedge1 x u) ∈ W
    rw [he,← (map_zero (wedge1 x)),← cwedge_lift]
    exact Submodule.subset_span ⟨_,liftPair u 0,⟨by simpa using hu,by simp⟩,rfl⟩
  apply le_antisymm
  · intro w hw
    have e : w = R (Rpart w) + Complex.I • R (Ipart w) := by funext t; change w t = ((w t).re : ℂ) + Complex.I * ((w t).im : ℂ); rw [mul_comm,Complex.re_add_im]
    rw [e]; exact W.add_mem (hre hw.1) (W.smul_mem _ (hre hw.2))
  · apply Submodule.span_le.mpr
    rintro _ ⟨z,v,hv,rfl⟩
    let x : V := (EuclideanSpace.equiv (Fin 32) ℝ).symm (fun i => (z i).re)
    let y : V := (EuclideanSpace.equiv (Fin 32) ℝ).symm (fun i => (z i).im)
    have hez : z = complexX x + Complex.I • complexX y := by funext i; change z i = ((z i).re : ℂ) + Complex.I * ((z i).im : ℂ); rw [mul_comm,Complex.re_add_im]
    have hn (a : V) : cwedge k (complexX a) v ∈ extendReal U := by
      rw [← lift_parts v,cwedge_lift]
      exact ⟨by rw [Rpart_lift]; exact Submodule.subset_span ⟨a,_,hv.1,rfl⟩,by rw [Ipart_lift]; exact Submodule.subset_span ⟨a,_,hv.2,rfl⟩⟩
    change cwedgeFirst k v z ∈ extendReal U
    rw [hez,map_add,map_smul]; exact (extendReal U).add_mem (hn x) ((extendReal U).smul_mem _ (hn y))
end
end Spin10InstantonComplex
