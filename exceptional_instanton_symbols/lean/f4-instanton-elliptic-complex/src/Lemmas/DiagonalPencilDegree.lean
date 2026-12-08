import Lemmas.DiagonalBlockModel
namespace F4InstantonComplex
open DiagCert
private lemma sandwich (E F : Form 2 →ₗ[ℝ] Form 3) (R : Form 3 →ₗ[ℝ] Form 3) (h : Fin 32) (i j : blockIx 2 h) : H 2 (fun s t => let T := s • E + (Real.sqrt 3*t) • F; blockMat h ((3:ℝ) • (LinearMap.adjoint T).comp (R.comp T)) i j) := by
  dsimp only
  simp only [blockMat,LinearMap.comp_apply,map_add,LinearMap.smul_apply,LinearMap.add_apply,map_smul,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]
  exact ((H.s.mul ((H.s.mul (H.const _)).add ((H.t.scale _).mul (H.const _)))).add ((H.t.scale _).mul ((H.s.mul (H.const _)).add ((H.t.scale _).mul (H.const _))))).scale _
private lemma diagSandwich (R : Form 3 →ₗ[ℝ] Form 3) (h : Fin 32) (i j : blockIx 2 h) : H 2 (fun s t => let T := wedge1 (k:=2) (diagV s t); blockMat h ((3:ℝ) • (LinearMap.adjoint T).comp (R.comp T)) i j) := by
  simp_rw [diag_wedge_linear]; exact sandwich _ _ _ _ _ _
lemma pencil_entry_deg (h : Fin 32) (i j : blockIx 2 h) : H 2 (fun s t => blockMat h (pencil s t) i j) := by
  unfold pencil; exact diagSandwich _ _ _ _
end F4InstantonComplex
