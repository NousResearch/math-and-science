import Lemmas.DiagonalComplementEntry
import Lemmas.DiagonalWedgePush
import Lemmas.DiagonalPencilSupport
namespace F4InstantonComplex.FrameCert.Diag
private theorem adjEval (l : Fin 2) (p : IncTuple 2) (x : Form 3) : LinearMap.adjoint (unitW l) x p = ∑ u, unitW l (formUnit p) u * x u := by rw [grade_entry_sum]; simp only [adjoint_rc]
private theorem colZero (l : Fin 2) (p : IncTuple 2) (x : Form 3) (hp : unitW l (formUnit p) = 0) : LinearMap.adjoint (unitW l) x p = 0 := by rw [adjEval]; simp [hp]
private theorem colVal (l : Fin 2) (p : IncTuple 2) (x : Form 3) (sg : ℤ) (u : IncTuple 3) (hp : unitW l (formUnit p) = (sg:ℝ) • formUnit u) : LinearMap.adjoint (unitW l) x p = (sg:ℝ) * x u := by rw [adjEval]; simp [hp,formUnit_apply,PiLp.smul_apply,smul_eq_mul,ite_mul,mul_ite]
attribute [local irreducible] frame3
set_option maxHeartbeats 600000 in
theorem slice_entry (h : Fin 32) (l m : Fin 2) (i j : blockIx 2 h) : pairScale i.val * LinearMap.adjoint (unitW l) (comp3 (unitW m (formUnit j.val))) i.val * scale (axis l) = (slice h.val (axis l) (axis m) (code i.val) (code j.val) : ℝ) * pairScale j.val * scale (axis m) := by
  have hi := wedge_push l i.val; have hj := wedge_push m j.val
  unfold columnShape at hi hj; unfold slice
  dsimp only at *
  split at hi
  · rename_i e; rw [colZero _ _ _ hi]; simp [e]
  · rename_i ne; obtain ⟨u,eu,gu,su,wu⟩ := hi
    split at hj
    · rename_i f; rw [hj]; simp [f]
    · rename_i nf; obtain ⟨v,ev,gv,sv,wv⟩ := hj
      rw [wv,map_smul,colVal _ _ _ _ _ wu]; simp only [PiLp.smul_apply,smul_eq_mul]
      simp only [ne,nf,or_self,ite_false,Int.cast_mul,←eu,←ev]
      have r := R_entry h.val u v (gu.trans i.property)
      rw [su,sv] at r
      linear_combination ((push (axis l) (code i.val)).1:ℝ) * ((push (axis m) (code j.val)).1:ℝ) * r
end F4InstantonComplex.FrameCert.Diag
