import Lemmas.ExteriorCoordinateAction
namespace F4InstantonComplex
noncomputable section
theorem alt_ext_inc {k : ℕ} {a b : V [⋀^Fin k]→ₗ[ℝ] ℝ} (h : ∀ t : IncTuple k, a (eVec ∘ t.val) = b (eVec ∘ t.val)) : a = b := by
  apply exteriorPower.alternatingMapLinearEquiv.injective
  apply (xb k VB).toBasis.ext
  intro t
  rw [OrthonormalBasis.coe_toBasis, xb_tuple, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  have he : eVec = ⇑VB := by funext i; simp [VB,EuclideanSpace.basisFun_apply,eVec,EuclideanSpace.single]
  simpa only [he] using h t

def covWedge {k : ℕ} (ξ : V) (a : V [⋀^Fin k]→ₗ[ℝ] ℝ) : V [⋀^Fin (k+1)]→ₗ[ℝ] ℝ :=
  AlternatingMap.alternatizeUncurryFin ((innerₗ V ξ).smulRight a)
theorem covWedge_eval {k : ℕ} (ξ : V) (a : V [⋀^Fin k]→ₗ[ℝ] ℝ) (x : Fin (k+1) → V) : covWedge ξ a x = ∑ j : Fin (k+1), (-1:ℝ)^(j:ℕ) * inner ℝ ξ (x j) * a (x ∘ j.succAbove) := by
  rw [covWedge, AlternatingMap.alternatizeUncurryFin_apply]
  apply Finset.sum_congr rfl; intro j _
  change ((-1 : ℤ)^(j:ℕ)) • ((inner ℝ ξ (x j)) • a (x ∘ j.succAbove)) = _
  simp [zsmul_eq_mul, mul_assoc]
theorem formAlt_wedge {k : ℕ} (ξ : V) (w : Form k) : formAlt (wedge1 ξ w) = covWedge ξ (formAlt w) := by
  apply alt_ext_inc; intro t
  rw [formAlt_coord,covWedge_eval]
  change (∑ j : Fin (k+1), _ ) = _
  apply Finset.sum_congr rfl; intro j _
  have ht := formAlt_coord w (⟨t.val ∘ j.succAbove,t.property.comp (Fin.strictMono_succAbove j)⟩ : IncTuple k)
  change _ = _ * formAlt w (eVec ∘ (t.val ∘ j.succAbove))
  rw [ht]
  have hξ (i : Fin 26) : inner ℝ ξ (eVec i) = ξ i := by change inner ℝ ξ (EuclideanSpace.single i 1) = _; simp [EuclideanSpace.inner_single_right]
  simp [Function.comp_def,hξ]
theorem formAct_wedge (g : V ≃ₗᵢ[ℝ] V) (k : ℕ) (ξ : V) (w : Form k) : formAct g (k+1) (wedge1 ξ w) = wedge1 (g ξ) (formAct g k w) := by
  have h (x : Fin (k+1) → V) : formAlt (formAct g (k+1) (wedge1 ξ w)) (g ∘ x) = formAlt (wedge1 (g ξ) (formAct g k w)) (g ∘ x) := by
    rw [formAlt_act, formAlt_wedge, formAlt_wedge, covWedge_eval,covWedge_eval]
    apply Finset.sum_congr rfl; intro j _
    change _ = _ * inner ℝ (g ξ) (g (x j)) * formAlt (formAct g k w) (g ∘ (x ∘ j.succAbove))
    rw [LinearIsometryEquiv.inner_map_map,formAlt_act]
  ext t
  have hh := h (g.symm ∘ (eVec ∘ t.val))
  simpa only [← Function.comp_assoc, LinearIsometryEquiv.self_comp_symm, Function.id_comp,formAlt_coord] using hh
end
end F4InstantonComplex
