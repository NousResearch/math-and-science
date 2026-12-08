import Lemmas.RegularRotationFormula
import Lemmas.TraceCoordinates
namespace F4InstantonComplex
private theorem operator_norm_of_mul (F : OpV) (hm : ∀ p q, liftOp F (cMul p q) = cMul (liftOp F p) (liftOp F q)) (v : V) : ‖F v‖ = ‖v‖ := by
  have h := congrArg Prod.fst (hm (0,v) (0,v))
  change jtrace (jmul (DX (0,v)) (DX (0,v))) / 3 = jtrace (jmul (DX (0,F v)) (DX (0,F v))) / 3 at h
  simp only [DX_zero] at h
  have h₁ := trace_coordinates v v; have h₂ := trace_coordinates (F v) (F v)
  rw [real_inner_self_eq_norm_sq] at h₁ h₂
  nlinarith [norm_nonneg v,norm_nonneg (F v)]
theorem regular_rotation_of_operator (i : Fin 26) (z : ℝ) (F : OpV)
    (hM : ∀ p q, liftOp F (cMul p q) = cMul (liftOp F p) (liftOp F q))
    (hD : ∀ p, cDet (liftOp F p) = cDet p)
    (hh : F regularH = regularCurve i z) : ∃ g ∈ orbitGroup, g regularH = regularCurve i z := by
  have sub_coord (p q : AC) : cSub p q = p-q := by
    apply traceCoordinates.symm.injective
    change DX (EX _) = DX (p-q); rw [DX_EX]
    dsimp only [DX]; rw [Albert.mk.injEq]; refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals first | rfl | (dsimp [Albert.sub, toAlbert]; ring)
  let L : V →ₗᵢ[ℝ] V := ⟨F.toLinearMap, operator_norm_of_mul F hM⟩
  let g : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.ofSurjective L ((LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp L.injective)
  refine ⟨g, ⟨hM, ?_, hD⟩, hh⟩
  intro p q; simp only [sub_coord]; change (p.1-q.1,F (p.2-q.2)) = (p.1-q.1, F p.2 - F q.2); rw [map_sub]
end F4InstantonComplex
