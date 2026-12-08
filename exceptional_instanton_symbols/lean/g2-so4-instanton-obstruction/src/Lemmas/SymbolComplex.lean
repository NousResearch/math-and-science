import Lemmas.Data

namespace G2So4InstantonObstruction

private theorem wedgeTwice (ξ : V) (v : Form 1) : wedge1 ξ (wedge1 ξ v) = 0 := by
  let f (i : Fin 8) : ℝ := v ⟨fun _ => i, fun a b h => by omega⟩
  have heval (a : IncTuple 1) : v a = f (a.1 0) := by
    apply congrArg (fun s : IncTuple 1 => v s)
    apply Subtype.ext
    funext j
    exact congrArg a.1 (Subsingleton.elim j 0)
  ext t
  simp [wedge1, Fin.sum_univ_succ, Function.comp_def, heval, Fin.succAbove]
  ring

theorem symbolComplex (ξ : V) : LinearMap.range (d1 ξ) ≤ LinearMap.ker (d2 ξ) := by
  rintro _ ⟨v, rfl⟩
  let a := wedge1 ξ v
  let p : Form 2 := Q2.orthogonalProjectionOnto a
  have hdiff : a - p ∈ so4Subspace := by
    have h := Submodule.sub_starProjection_mem_orthogonal (K := Q2) a
    simpa only [p, Submodule.coe_orthogonalProjectionOnto_apply, Q2, Submodule.orthogonal_orthogonal] using h
  have hW : wedge1 ξ (a - p) ∈ W3 :=
    Submodule.subset_span (show ∃ (ζ : V) (ω : Form 2), ω ∈ so4Subspace ∧ wedge1 ξ (a - p) = wedge1 ζ ω from ⟨ξ, a - p, hdiff, rfl⟩)
  rw [map_sub, show wedge1 ξ a = 0 from wedgeTwice ξ v, zero_sub] at hW
  change Q3.orthogonalProjectionOnto (wedge1 ξ p) = 0
  apply Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
  exact W3.le_orthogonal_orthogonal ((Submodule.neg_mem_iff _).mp hW)

end G2So4InstantonObstruction
