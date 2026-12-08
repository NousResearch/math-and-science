import Lemmas.RegularRotationOperator
import Lemmas.AlbertNewtonCubic
namespace F4InstantonComplex
private theorem newton_coord (p : AC) : 6*cDet p = (3*p.1)^3 - 3*(3*p.1)*(3*(cMul p p).1) + 2*(3*(cMul (cMul p p) p).1) := by
  have tr (q : AC) : jtrace (DX q) = 3*q.1 := by
    have e := congrArg Prod.fst (EX_DX q); change jtrace (DX q)/3=q.1 at e; linarith
  have e := albert_newton_cubic (DX p)
  change 6*jdet (DX p) = _
  rw [← tr p, ← tr (cMul p p), ← tr (cMul (cMul p p) p)]
  simpa only [cMul,DX_EX] using e
theorem regular_rotation_of_product (i : Fin 26) (hi : 2 ≤ i.val) (z : ℝ)
    (hm : ∀ p q, liftOp (rotationOperator i z) (cMul p q) = cMul (liftOp (rotationOperator i z) p) (liftOp (rotationOperator i z) q)) : ∃ g ∈ orbitGroup, g regularH = regularCurve i z := by
  let F := rotationOperator i z
  apply regular_rotation_of_operator i z F hm _ (rotationOperator_regular i hi z)
  intro p
  have ha := newton_coord (liftOp F p)
  have hb := newton_coord p
  change ∀ p q, liftOp F (cMul p q) = cMul (liftOp F p) (liftOp F q) at hm
  rw [← hm, ← hm] at ha
  have h (q : AC) : (liftOp F q).1=q.1 := rfl
  simp only [h] at ha
  linarith only [ha,hb]
end F4InstantonComplex
