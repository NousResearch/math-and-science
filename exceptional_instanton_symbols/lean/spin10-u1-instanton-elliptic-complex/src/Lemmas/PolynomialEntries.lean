import Lemmas.FrozenForms

namespace Spin10InstantonComplex

open MvPolynomial

theorem polynomial_middle : IsHomogeneousPolySymbol 2 middle := by
  classical
  let A : V →ₗ[ℝ] (Q3 →ₗ[ℝ] Q4) := {
    toFun := fourth
    map_add' := fun x y => by
      simp only [fourth, (wedge_parameter (k := 3) x y 1).1, LinearMap.add_comp, LinearMap.comp_add]
    map_smul' := fun r x => by
      simp only [fourth, (wedge_parameter (k := 3) x x r).2, LinearMap.smul_comp, LinearMap.comp_smul, RingHom.id_apply] }
  let b := EuclideanSpace.basisFun (Fin 32) ℝ
  have expand (x : V) (w : Q3) : fourth x w = ∑ i, x i • fourth (b i) w := by
    change (A x) w = ∑ i, x i • (A (b i)) w
    have hx : ∑ i, x i • b i = x := b.sum_repr x
    have ha := congrArg (fun y => (A y) w) hx.symm
    simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] using ha
  intro u v
  let c (i j : Fin 32) := inner ℝ (fourth (b i) u) (fourth (b j) v)
  refine ⟨∑ i, ∑ j, X i * (X j * C (c i j)), ?_, ?_⟩
  · apply IsHomogeneous.sum
    intro i _
    apply IsHomogeneous.sum
    intro j _
    exact (isHomogeneous_X ℝ i).mul ((isHomogeneous_X ℝ j).mul (isHomogeneous_C _ _))
  · intro x
    change inner ℝ (LinearMap.adjoint (fourth x) (fourth x u)) v = _
    rw [LinearMap.adjoint_inner_left, expand x u, expand x v, sum_inner]
    simp only [inner_sum, map_sum, map_mul, eval_X, eval_C, c]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact (real_inner_smul_left (fourth (b i) u) (x j • fourth (b j) v) (x i)).trans
      (congrArg (fun t : ℝ => x i * t) (real_inner_smul_right (fourth (b i) u) (fourth (b j) v) (x j)))

end Spin10InstantonComplex
