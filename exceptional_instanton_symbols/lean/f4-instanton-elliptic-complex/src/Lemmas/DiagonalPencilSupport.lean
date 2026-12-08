import Lemmas.DiagonalBlockModel
import Lemmas.FrameTripleTrace
namespace F4InstantonComplex
open FrameCert
private def respects {k l} (A : Form k →ₗ[ℝ] Form l) := ∀ p q, grade p ≠ grade q → A (formUnit q) p = 0
private theorem expForm {k} (x : Form k) : x = ∑ q, (x q) • formUnit q := by
  ext p; change _ = (PiLp.proj 2 (fun _ : IncTuple k => ℝ) p : Form k →L[ℝ] ℝ) _; rw [map_sum]; simp [formUnit_apply,PiLp.proj_apply]
theorem grade_entry_sum {k l} (A : Form k →ₗ[ℝ] Form l) (x : Form k) (p : IncTuple l) : A x p = ∑ q, A (formUnit q) p * x q := by
  conv_lhs => rw [expForm x,map_sum]
  change (PiLp.proj 2 (fun _ : IncTuple l => ℝ) p : Form l →L[ℝ] ℝ) _ = _; rw [map_sum]; simp [PiLp.proj_apply,mul_comm]
private theorem resp_comp {k l m} {A : Form l →ₗ[ℝ] Form m} {B : Form k →ₗ[ℝ] Form l} (ha : respects A) (hb : respects B) : respects (A.comp B) := by
  intro p q hn; rw [LinearMap.comp_apply,grade_entry_sum]; apply Finset.sum_eq_zero; intro r _; by_cases e : grade p=grade r
  · rw [hb r q (e ▸ hn),mul_zero]
  · rw [ha p r e,zero_mul]
private theorem resp_smul {k l} {A : Form k →ₗ[ℝ] Form l} (a : ℝ) (h : respects A) : respects (a • A) := by intro p q hn; simp [h p q hn]
private theorem resp_diag (s t : ℝ) : respects (wedge1 (k:=2) (diagV s t)) := by
  intro p q hn; change (∑ a : Fin 3, (-1:ℝ)^a.val * diagV s t (p.val a)*formUnit q (cut p a)) = 0
  apply Finset.sum_eq_zero; intro a _; by_cases e : cut p a = q
  · have nz : deg (p.val a) ≠ 0 := by intro z; apply hn; rw [grade_cut p a,z,e,Nat.zero_xor]
    have ni : 2 ≤ (p.val a).val := by by_contra! h; exact nz (by simp [deg,h])
    have n0 : p.val a ≠ 0 := by intro h; rw [h] at ni; contradiction
    have n1 : p.val a ≠ 1 := by intro h; rw [h] at ni; contradiction
    simp [diagV,eVec,n0,n1]
  · simp [formUnit_apply,e]
theorem pencil_cross_grade (s t : ℝ) (p q : IncTuple 2) (hn : grade p ≠ grade q) : pencil s t (formUnit q) p = 0 := by
  have f : respects frame3 := by
    intro i j ne; have h := frame3_rat_entry i j; rw [rat3_cross i j ne] at h; simp only [Rat.cast_zero, zero_mul] at h; apply (mul_eq_zero.mp h).resolve_left; exact ne_of_gt (mul_pos (mul_pos (scale_pos _) (scale_pos _)) (scale_pos _))
  have e := resp_diag s t
  have adj : respects (LinearMap.adjoint (wedge1 (k:=2) (diagV s t))) := by intro i j ne; rw [adjoint_rc]; exact e _ _ ne.symm
  have r : respects ((192:ℝ) • LinearMap.id -(32:ℝ) • frame3 + frame3.comp frame3) := by
    intro i j ne; have nij : i ≠ j := fun z => ne (z ▸ rfl); have f2 : frame3 (frame3 (formUnit j)) i = 0 := resp_comp f f i j ne; simp [formUnit_apply,nij,f _ _ ne,f2]
  exact (resp_smul 3 (resp_comp adj (resp_comp r e))) p q hn
end F4InstantonComplex
